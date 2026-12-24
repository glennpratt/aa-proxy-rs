use crate::web::ServerEvent;
use nix::sys::signal::{kill as nix_kill, Signal};
use nix::unistd::Pid;
use shell_words;
use simplelog::*;
use std::path::PathBuf;
use std::sync::Arc;
use tokio::fs;
use tokio::process::{Child, Command};
use tokio::sync::mpsc::Sender;
use tokio::sync::{broadcast, mpsc, Mutex, RwLock};
use tokio::time::{sleep, Duration};

// protobuf stuff:
include!(concat!(env!("OUT_DIR"), "/protos/mod.rs"));
use crate::ev::protos::*;
use crate::ev::SensorMessageId::*;
use crate::mitm::Packet;
use crate::mitm::{ENCRYPTED, FRAME_TYPE_FIRST, FRAME_TYPE_LAST};
use protobuf::Message;

use serde::{Deserialize, Serialize};

pub static FORD_EV_MODEL: &[u8] = include_bytes!("protos/ford_ev_model.bin");
pub const EV_MODEL_FILE: &str = concat!(crate::base_config_dir!(), "/ev_model.bin");

// module name for logging engine
const NAME: &str = "<i><bright-black> ev: </>";

// Just a generic Result type to ease error handling for us. Errors in multithreaded
// async contexts needs some extra restrictions
type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;

#[derive(Debug, Clone, PartialEq, Deserialize, Serialize)]
pub struct BatteryData {
    pub battery_level_percentage: Option<f32>,
    pub battery_level_wh: Option<u64>,
    pub battery_capacity_wh: Option<u64>,
    pub reference_air_density: Option<f32>,
    pub external_temp_celsius: Option<f32>,
    /// The car's own estimate. Makes the model use as much energy as the car reckons.
    #[serde(default)]
    pub range_km: Option<f32>,
}

#[derive(Debug)]
pub enum EvTaskCommand {
    Start(String), // command line: executable path plus arguments as one string
    Stop,
    Terminate,
}

fn scale_percent_to_value(percent: f32, max_value: u64) -> u64 {
    let scaled = (percent as f64 / 100.0) * max_value as f64;
    scaled.round() as u64
}

/// Steady speed at which the model has to use what the car's range estimate says. A car
/// reckons with mixed driving, which costs about as much as this.
const RANGE_SPEED: f64 = 25.0; // m/s = 90 km/h
/// Below this the level's whole percents make the consumption too rough.
const RANGE_MIN_LEVEL: f32 = 15.0;
/// Maps plans the route again when the constant road load moves by 50 N or more.
const ROAD_LOAD_STEP: f64 = 30.0;
/// The constant road load last derived from the car's range, in N.
static ROAD_LOAD: std::sync::Mutex<Option<f64>> = std::sync::Mutex::new(None);

/// `y` at `x` on a line through `points` (ascending x), flat beyond the ends.
fn interpolate(points: &[(f64, f64)], x: f64) -> f64 {
    let i = points.partition_point(|p| p.0 < x);
    match (i.checked_sub(1).map(|i| points[i]), points.get(i)) {
        (Some((x0, y0)), Some(&(x1, y1))) => y0 + (y1 - y0) * (x - x0) / (x1 - x0),
        (Some((_, y)), None) | (None, Some(&(_, y))) => y,
        (None, None) => 0.0,
    }
}

/// A sint32 that ev.proto reads as uint64.
fn zigzag(v: u64) -> f64 {
    ((v >> 1) as i64 ^ -((v & 1) as i64)) as f64
}

/// What the energy model uses at a steady speed on the flat, in Wh/km, with `constant`
/// as its road load's constant part. The fields (Google's "Vehicle energy model"):
/// 1.7 outside temperature, 2 road load in N, N/(m/s), N/(m/s)^2, 3.7 drivetrain loss by
/// speed and power at the wheels, 5.4 battery loss by power, 7 other use by temperature.
fn model_wh_per_km(m: &ev::EnergyModelControl, constant: f64, speed: f64) -> f64 {
    let wheels = speed
        * (constant
            + speed * f64::from(m.u2.u2.u1)
            + speed * speed * f64::from(m.u2.u3.u1));
    let by_speed: Vec<_> = m
        .u3
        .u7
        .iter()
        .map(|row| {
            let losses: Vec<_> = row
                .u2
                .iter()
                .map(|p| (zigzag(p.u1.unwrap_or(0)), p.u2.u1 as f64))
                .collect();
            (
                f64::from(row.u1.unwrap_or(0.0)),
                interpolate(&losses, wheels),
            )
        })
        .collect();
    let other: Vec<_> = m
        .u7
        .iter()
        .map(|t| (f64::from(t.u1), t.u4.u1 as f64))
        .collect();
    let drawn = wheels
        + interpolate(&by_speed, speed)
        + interpolate(&other, f64::from(m.u1.u7));
    let inside: Vec<_> = m
        .u5
        .u4
        .iter()
        .map(|p| (zigzag(p.u1), p.u2.u1 as f64))
        .collect();
    (drawn + interpolate(&inside, drawn)) / speed / 3.6
}

/// The constant road load with which the model uses `wh_per_km`; None if no sensible
/// one does.
fn road_load_for(m: &ev::EnergyModelControl, wh_per_km: f64) -> Option<f64> {
    let (mut low, mut high) = (0.0, 1500.0);
    let uses = |n| model_wh_per_km(m, n, RANGE_SPEED);
    if !(uses(low)..uses(high)).contains(&wh_per_km) {
        return None;
    }
    while high - low > 0.5 {
        let mid = (low + high) / 2.0;
        if uses(mid) < wh_per_km {
            low = mid;
        } else {
            high = mid;
        }
    }
    Some(low.round())
}

/// Fit the model to the car's own range estimate, or to the last usable one: the EV9
/// says 0 for a moment after it is switched on.
fn fit_to_range(m: &mut ev::EnergyModelControl, batt: &BatteryData) {
    let mut last = ROAD_LOAD.lock().unwrap_or_else(|e| e.into_inner());
    if let (Some(range), Some(level)) = (batt.range_km, batt.battery_level_percentage) {
        let wh = m.u1.u3.u1 as f64;
        if range > 0.0 && level >= RANGE_MIN_LEVEL {
            let used = wh / f64::from(range);
            match road_load_for(m, used) {
                Some(n) if last.is_none_or(|l| (n - l).abs() >= ROAD_LOAD_STEP) => {
                    info!(
                        "{} the car reckons with {:.0} Wh/km: road load {} N",
                        NAME, used, n
                    );
                    *last = Some(n);
                }
                Some(_) => {}
                None => warn!("{} {:.0} Wh/km is out of the model's reach", NAME, used),
            }
        }
    }
    if let Some(n) = *last {
        m.u2.mut_or_insert_default().u1.mut_or_insert_default().u1 = n as f32;
    }
}

/// The last reading, kept over a restart of this program but not of the box: the car may
/// have been charged by then, and says how full it is within a minute or two.
#[derive(Debug, Deserialize, Serialize)]
struct KeptBattery {
    boot: String,
    uptime: f64,
    battery: BatteryData,
}

/// After this long a reading is not worth repeating.
const KEEP_BATTERY_SECS: f64 = 30.0 * 60.0;

fn kept_battery_file() -> PathBuf {
    std::env::temp_dir().join("aa-proxy-rs-battery.json")
}

async fn boot_and_uptime() -> Option<(String, f64)> {
    let boot = fs::read_to_string("/proc/sys/kernel/random/boot_id")
        .await
        .ok()?;
    let uptime = fs::read_to_string("/proc/uptime").await.ok()?;
    Some((
        boot.trim().into(),
        uptime.split_whitespace().next()?.parse().ok()?,
    ))
}

async fn keep_battery(file: &std::path::Path, battery: &BatteryData) {
    let Some((boot, uptime)) = boot_and_uptime().await else {
        return;
    };
    let kept = KeptBattery {
        boot,
        uptime,
        battery: battery.clone(),
    };
    if let Ok(json) = serde_json::to_vec(&kept) {
        if let Err(e) = fs::write(file, json).await {
            debug!("{} can't keep the battery reading: {}", NAME, e);
        }
    }
}

async fn kept_battery(file: &std::path::Path) -> Option<BatteryData> {
    let kept: KeptBattery = serde_json::from_slice(&fs::read(file).await.ok()?).ok()?;
    let (boot, uptime) = boot_and_uptime().await?;
    let age = uptime - kept.uptime;
    (kept.boot == boot && (0.0..KEEP_BATTERY_SECS).contains(&age)).then_some(kept.battery)
}

/// Counts what was sent, to see whether a reading came in meanwhile.
static SENT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Android Auto just asked for the battery, but the car only reports changes: repeat the
/// last reading, unless the car sends one in the next moments.
pub fn repeat_last_reading(tx: Sender<Packet>, ch: u8, last: Arc<RwLock<Option<BatteryData>>>) {
    use std::sync::atomic::Ordering::Relaxed;
    let before = SENT.load(Relaxed);
    tokio::spawn(async move {
        sleep(Duration::from_secs(2)).await;
        let Some(batt) = kept_battery(&kept_battery_file()).await else {
            return;
        };
        if SENT.load(Relaxed) != before {
            return;
        }
        info!("{} nothing from the car yet: repeating the last reading", NAME);
        if let Err(e) = send_model(&tx, ch, &batt).await {
            warn!("{} EV model error: {}", NAME, e);
            return;
        }
        last.write().await.get_or_insert(batt);
    });
}

type SharedPacketSender = Arc<Mutex<Option<Sender<Packet>>>>;
type SharedSensorChannel = Arc<Mutex<Option<u8>>>;

fn validate_battery_data(data: &BatteryData) -> std::result::Result<(), String> {
    if let Some(level) = data.battery_level_percentage {
        if !level.is_finite() || !(0.0..=100.0).contains(&level) {
            return Err(format!(
                "battery_level_percentage out of range: {level} (expected 0.0-100.0)"
            ));
        }
    } else if data.battery_level_wh.is_none() {
        return Err("Either `battery_level_percentage` or `battery_level_wh` has to be set".into());
    }
    Ok(())
}

fn battery_from_topic(event: &ServerEvent) -> std::result::Result<Option<BatteryData>, String> {
    if event.topic != "battery" {
        return Ok(None);
    }
    let data: BatteryData = serde_json::from_str(&event.payload).map_err(|e| e.to_string())?;
    validate_battery_data(&data)?;
    Ok(Some(data))
}

/// Common input path for POST /battery and the process-wide battery topic.
pub async fn receive_battery_data(
    data: BatteryData,
    tx: &SharedPacketSender,
    sensor_channel: &SharedSensorChannel,
    last_battery_data: Arc<RwLock<Option<BatteryData>>>,
) -> std::result::Result<(), String> {
    validate_battery_data(&data)?;
    info!("{} Received battery data: {:?}", NAME, data);
    let channel = *sensor_channel.lock().await;
    let sender = tx.lock().await.clone();
    match (channel, sender) {
        (Some(ch), Some(sender)) => {
            if let Err(e) = send_ev_data(sender, ch, data, last_battery_data).await {
                error!("{} EV model error: {}", NAME, e);
            }
        }
        _ => warn!("{} Not sending packet because no sensor channel yet", NAME),
    }
    Ok(())
}

/// Subscribe before hooks start so on-create events are also received.
pub fn spawn_battery_topic_collector(
    mut events: broadcast::Receiver<ServerEvent>,
    tx: SharedPacketSender,
    sensor_channel: SharedSensorChannel,
    last_battery_data: Arc<RwLock<Option<BatteryData>>>,
) {
    tokio::spawn(async move {
        loop {
            match events.recv().await {
                Ok(event) => match battery_from_topic(&event) {
                    Ok(Some(data)) => {
                        if let Err(e) = receive_battery_data(
                            data,
                            &tx,
                            &sensor_channel,
                            last_battery_data.clone(),
                        )
                        .await
                        {
                            warn!("{} rejected battery topic: {}", NAME, e);
                        }
                    }
                    Ok(None) => {}
                    Err(e) => warn!("{} rejected battery topic: {}", NAME, e),
                },
                Err(broadcast::error::RecvError::Lagged(count)) => {
                    warn!("{} battery topic collector skipped {} events", NAME, count);
                }
                Err(broadcast::error::RecvError::Closed) => break,
            }
        }
    });
}

/// EV sensor batch data send
pub async fn send_ev_data(
    tx: Sender<Packet>,
    sensor_ch: u8,
    batt: BatteryData,
    last_battery: Arc<RwLock<Option<BatteryData>>>,
) -> Result<()> {
    SENT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    send_model(&tx, sensor_ch, &batt).await?;

    // let the overlay templates use the battery values
    crate::overlay_vars::update_battery(&batt);

    // save last battery state
    keep_battery(&kept_battery_file(), &batt).await;
    *last_battery.write().await = Some(batt);

    Ok(())
}

async fn send_model(tx: &Sender<Packet>, sensor_ch: u8, batt: &BatteryData) -> Result<()> {
    // obtain binary model data
    let model_path: PathBuf = PathBuf::from(EV_MODEL_FILE);
    let data = if fs::try_exists(&model_path).await? {
        // reading model from file
        fs::read(&model_path).await?
    } else {
        // default initial sample Ford data
        FORD_EV_MODEL.to_vec()
    };

    // parse
    let mut msg = SensorBatch::parse_from_bytes(&data)?;

    // apply our changes
    if let Some(capacity_wh) = batt.battery_capacity_wh {
        msg.energy_model_control[0]
            .u1
            .as_mut()
            .unwrap()
            .u4
            .as_mut()
            .unwrap()
            .u1 = capacity_wh;
    }
    if let Some(level_wh) = batt.battery_level_wh {
        msg.energy_model_control[0]
            .u1
            .as_mut()
            .unwrap()
            .u3
            .as_mut()
            .unwrap()
            .u1 = level_wh;
    }
    if let Some(level) = batt.battery_level_percentage {
        msg.energy_model_control[0]
            .u1
            .as_mut()
            .unwrap()
            .u3
            .as_mut()
            .unwrap()
            .u1 = scale_percent_to_value(level, msg.energy_model_control[0].u1.u4.u1);
    }
    if let Some(reference_air_density) = batt.reference_air_density {
        msg.energy_model_control[0].u1.as_mut().unwrap().u6 = reference_air_density;
    }
    if let Some(external_temp_celsius) = batt.external_temp_celsius {
        msg.energy_model_control[0].u1.as_mut().unwrap().u7 = external_temp_celsius;
    }
    fit_to_range(&mut msg.energy_model_control[0], batt);

    // creating back binary data for sending
    let mut payload: Vec<u8> = msg.write_to_bytes()?;
    // add SENSOR header
    payload.insert(0, ((SENSOR_MESSAGE_BATCH as u16) >> 8) as u8);
    payload.insert(1, ((SENSOR_MESSAGE_BATCH as u16) & 0xff) as u8);

    let pkt = Packet {
        channel: sensor_ch,
        flags: ENCRYPTED | FRAME_TYPE_FIRST | FRAME_TYPE_LAST,
        final_length: None,
        payload: payload,
    };
    tx.send(pkt).await?;
    info!("{} injecting ENERGY_MODEL_DATA packet...", NAME);
    Ok(())
}

pub async fn spawn_ev_client_task() -> (
    tokio::task::JoinHandle<()>,
    tokio::sync::mpsc::Sender<EvTaskCommand>,
) {
    let (tx, mut rx) = mpsc::channel::<EvTaskCommand>(10);

    let handle = tokio::spawn(async move {
        let mut child: Option<Child> = None;

        while let Some(cmd) = rx.recv().await {
            match cmd {
                EvTaskCommand::Start(cmd_line) => {
                    if child.is_some() {
                        info!("{} process already running.", NAME);
                    } else {
                        match shell_words::split(&cmd_line) {
                            Ok(tokens) if !tokens.is_empty() => {
                                let program = &tokens[0];
                                let args = &tokens[1..];
                                info!("{} starting process: {} {:?}", NAME, program, args);

                                let process = Command::new(program)
                                    .args(args)
                                    .spawn()
                                    .expect("Failed to start process");

                                child = Some(process);
                            }
                            Ok(_) => {
                                info!("{} empty command string, nothing to run.", NAME);
                            }
                            Err(e) => {
                                error!("{} failed to parse command: {:?}", NAME, e);
                            }
                        }
                    }
                }

                EvTaskCommand::Stop => {
                    if let Some(mut proc) = child.take() {
                        if let Some(pid) = proc.id() {
                            info!("{} sending SIGTERM to process {}", NAME, pid);
                            let _ = nix_kill(Pid::from_raw(pid as i32), Signal::SIGTERM);
                            sleep(Duration::from_secs(2)).await;

                            match proc.try_wait() {
                                Ok(Some(status)) => {
                                    info!("{} process exited with status: {:?}", NAME, status);
                                }
                                Ok(None) => {
                                    info!("{} process still running, sending SIGKILL...", NAME);
                                    let _ = nix_kill(Pid::from_raw(pid as i32), Signal::SIGKILL);
                                    let _ = proc.wait().await;
                                    info!("{} process killed.", NAME);
                                }
                                Err(e) => {
                                    error!("{} error checking process status: {:?}", NAME, e);
                                }
                            }
                        } else {
                            info!("{} process has no PID (already exited?)", NAME);
                        }
                    } else {
                        info!("{} no process to stop.", NAME);
                    }
                }

                EvTaskCommand::Terminate => {
                    info!("{} terminating task...", NAME);
                    if let Some(mut proc) = child.take() {
                        if let Some(pid) = proc.id() {
                            let _ = nix_kill(Pid::from_raw(pid as i32), Signal::SIGKILL);
                            let _ = proc.wait().await;
                        }
                    }
                    break;
                }
            }
        }

        info!("{} task finished.", NAME);
    });

    (handle, tx)
}

#[cfg(test)]
mod battery_topic_tests {
    use super::*;
    use tokio::time::timeout;

    fn event(topic: &str, payload: &str) -> ServerEvent {
        ServerEvent {
            topic: topic.into(),
            payload: payload.into(),
        }
    }

    #[test]
    fn only_battery_is_decoded() {
        assert!(battery_from_topic(&event("other", "not json"))
            .unwrap()
            .is_none());
        let data = battery_from_topic(&event("battery", r#"{"battery_level_percentage":75}"#))
            .unwrap()
            .unwrap();
        assert_eq!(data.battery_level_percentage, Some(75.0));
        assert!(
            battery_from_topic(&event("battery", r#"{"battery_level_wh":12000}"#))
                .unwrap()
                .is_some()
        );
    }

    #[test]
    fn invalid_topic_data_uses_the_http_validation() {
        for payload in [
            "not json",
            "null",
            "{}",
            r#"{"battery_level_percentage":-1}"#,
            r#"{"battery_level_percentage":101}"#,
            r#"{"battery_level_percentage":"75"}"#,
        ] {
            assert!(
                battery_from_topic(&event("battery", payload)).is_err(),
                "{payload}"
            );
        }
        let mut data: BatteryData =
            serde_json::from_str(r#"{"battery_level_percentage":75}"#).unwrap();
        data.battery_level_percentage = Some(f32::NAN);
        assert!(validate_battery_data(&data).is_err());
    }

    #[test]
    fn model_follows_the_cars_range() {
        let mut m = SensorBatch::parse_from_bytes(FORD_EV_MODEL)
            .unwrap()
            .energy_model_control
            .remove(0);
        // An F-150 Lightning on a warm day: about 300 Wh/km at 90 km/h.
        let ford = model_wh_per_km(&m, f64::from(m.u2.u1.u1), RANGE_SPEED);
        assert!((200.0..400.0).contains(&ford), "{ford}");
        for used in [250.0, 320.0, 400.0] {
            let n = road_load_for(&m, used).unwrap();
            assert!((model_wh_per_km(&m, n, RANGE_SPEED) - used).abs() < 1.0);
        }
        assert_eq!(road_load_for(&m, 20.0), None);

        // The EV9, 2026-12-23: 73 % of 99.8 kWh for 334 km, then 0 for a moment.
        let mut batt = BatteryData {
            battery_level_percentage: Some(73.0),
            battery_level_wh: None,
            battery_capacity_wh: Some(99800),
            reference_air_density: None,
            external_temp_celsius: None,
            range_km: Some(240.0),
        };
        m.u1.mut_or_insert_default().u3.mut_or_insert_default().u1 = 72854;
        fit_to_range(&mut m, &batt);
        let fitted = m.u2.u1.u1;
        assert!((model_wh_per_km(&m, f64::from(fitted), RANGE_SPEED) - 303.6).abs() < 1.0);
        batt.range_km = None;
        m.u2.as_mut().unwrap().u1.as_mut().unwrap().u1 = 1.0;
        fit_to_range(&mut m, &batt);
        assert_eq!(m.u2.u1.u1, fitted);
        // A small change isn't worth a new route.
        batt.range_km = Some(238.0);
        fit_to_range(&mut m, &batt);
        assert_eq!(m.u2.u1.u1, fitted);
        *ROAD_LOAD.lock().unwrap() = None;
    }

    #[tokio::test]
    async fn keeps_a_reading_for_this_boot() {
        let file = std::env::temp_dir().join(format!("aa-proxy-kept-{}", std::process::id()));
        let batt: BatteryData =
            serde_json::from_str(r#"{"battery_level_percentage":73,"range_km":334}"#).unwrap();
        keep_battery(&file, &batt).await;
        assert_eq!(kept_battery(&file).await, Some(batt));
        // Another boot's, or an old one, is not used.
        let mut kept: KeptBattery =
            serde_json::from_slice(&fs::read(&file).await.unwrap()).unwrap();
        kept.uptime -= KEEP_BATTERY_SECS + 60.0;
        fs::write(&file, serde_json::to_vec(&kept).unwrap()).await.unwrap();
        assert_eq!(kept_battery(&file).await, None);
        keep_battery(&file, &kept.battery).await;
        let text = fs::read_to_string(&file).await.unwrap();
        fs::write(&file, text.replace(&kept.boot, "another")).await.unwrap();
        assert_eq!(kept_battery(&file).await, None);
        fs::remove_file(&file).await.unwrap();
    }

    #[tokio::test]
    async fn topic_reaches_the_real_ev_model_sender_once() {
        let (events, rx) = broadcast::channel(16);
        let (packets, mut packet_rx) = mpsc::channel(16);
        let last = Arc::new(RwLock::new(None));
        spawn_battery_topic_collector(
            rx,
            Arc::new(Mutex::new(Some(packets))),
            Arc::new(Mutex::new(Some(7))),
            last.clone(),
        );
        events
            .send(event(
                "battery",
                r#"{"battery_level_percentage":75,"battery_capacity_wh":50000}"#,
            ))
            .unwrap();
        let packet = timeout(Duration::from_secs(2), packet_rx.recv())
            .await
            .unwrap()
            .unwrap();
        assert_eq!(packet.channel, 7);
        assert_eq!(
            &packet.payload[..2],
            &(SENSOR_MESSAGE_BATCH as u16).to_be_bytes()
        );
        let model = SensorBatch::parse_from_bytes(&packet.payload[2..]).unwrap();
        assert_eq!(model.energy_model_control[0].u1.u3.u1, 37500);
        timeout(Duration::from_secs(2), async {
            loop {
                if last.read().await.is_some() {
                    break;
                }
                tokio::task::yield_now().await;
            }
        })
        .await
        .unwrap();
        assert_eq!(
            last.read().await.as_ref().unwrap().battery_level_percentage,
            Some(75.0)
        );
        assert!(packet_rx.try_recv().is_err());
    }
}
