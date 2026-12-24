//! Video injection: replace the phone's main-display video with an external
//! H.264 stream (e.g. a parked-car movie), then hand the screen back.
//!
//! The phone only sends video when its screen changes, so the injected stream
//! cannot ride on the phone's frames one-for-one. Instead, while injecting:
//!
//! * the phone's DATA/CODEC_CONFIG messages on the main video channel are
//!   dropped, and the proxy acknowledges each one itself (MEDIA_MESSAGE_ACK
//!   with the phone's session id), so the phone keeps rendering normally;
//! * the proxy sends its own CODEC_CONFIG + DATA messages to the head unit on
//!   the same channel and session, paced by the head unit's `max_unacked`
//!   window;
//! * the head unit's ACKs are split: ACKs owed to phone frames that were
//!   forwarded before the switch go to the phone, the rest are ours and are
//!   consumed here.
//!
//! Handing back: the phone's last CODEC_CONFIG is replayed to the head unit,
//! the phone is asked for a fresh IDR with the same VIDEO_FOCUS_NOTIFICATION
//! native→projected toggle the media tap uses, and phone frames are dropped
//! (and acknowledged) until that IDR arrives.
//!
//! The source is a raw Annex-B H.264 byte stream over HTTP
//! (`video_inject_source`, e.g. `http://127.0.0.1:8080/api/car-video.h264`),
//! requested with `?w=&h=&fps=&mt=&mb=&ml=&mr=`: the best size the head unit
//! offers, its frame rate there, and the margins it hides (top, bottom, left,
//! right), so the picture can be fitted to what is visible. If the phone chose
//! another size, a START with the better configuration index goes first, and one
//! with the phone's index on the way back. The stream must be Constrained Baseline without B-frames, with an access unit
//! delimiter before every frame and SPS/PPS repeated on every IDR.
//!
//! Disabled unless `video_inject_source` is set; nothing on the video path
//! changes until injection is switched on via POST /video-inject.
//!
//! Park gate: injection only starts while the head unit's latest driving
//! status allows video (no DRIVE_STATUS_NO_VIDEO bit), and it hands the screen
//! back as soon as the head unit reports NO_VIDEO. On the EV9 that bit is set
//! in any gear but P, even standing still. A head unit that never sends
//! driving status never allows injection.

use crate::mitm::protos::Config as MediaConfig;
use crate::mitm::protos::MediaMessageId::*;
use crate::mitm::protos::*;
use crate::mitm::{
    Packet, PacketAction, ProxyType, ENCRYPTED, FRAME_TYPE_FIRST, FRAME_TYPE_LAST, FRAME_TYPE_MASK,
};
use crate::packet_fragment::{
    fragment_plain_payload, openauto_continuation_fragment_payload_bytes,
    PlainPayloadFragmentOptions, DEFAULT_FIRST_FRAGMENT_PAYLOAD_BYTES,
};
use protobuf::Message;
use serde::Serialize;
use simplelog::*;
use std::sync::{LazyLock, Mutex};
use std::time::{Duration, Instant};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::sync::mpsc::Sender;
use tokio::sync::Notify;

const NAME: &str = "<i><bright-black> video-inject: </>";

/// The head unit acknowledges CODEC_CONFIG messages as well as DATA.
const ACK_CODEC_CONFIG: bool = true;
/// Give up waiting for the phone's IDR after handing back and forward anyway.
const RETURN_IDR_TIMEOUT: Duration = Duration::from_secs(3);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Mode {
    Phone,
    /// Asked for; the phone's video stays until our first frame is here.
    Starting,
    Injecting,
    Returning,
}

/// One of the head unit's video configurations, in its order (START refers to
/// them by index).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct VideoSize {
    pub width: u32,
    pub height: u32,
    pub fps: u32,
    /// Hidden pixels: top, bottom, left, right.
    pub margins: [u32; 4],
}

impl VideoSize {
    fn from_config(c: &VideoConfiguration) -> Option<Self> {
        // The enum names are VIDEO_<w>x<h>.
        let name = format!("{:?}", c.codec_resolution());
        let (w, h) = name.strip_prefix("VIDEO_")?.split_once('x')?;
        let m = &c.ui_config.margins;
        // The margins are given twice: as a total, and usually split by side.
        let split = |a: u32, b: u32, total: u32| match a + b {
            0 => (total / 2, total - total / 2),
            _ => (a, b),
        };
        let (top, bottom) = split(m.top(), m.bottom(), c.height_margin());
        let (left, right) = split(m.left(), m.right(), c.width_margin());
        Some(VideoSize {
            width: w.parse().ok()?,
            height: h.parse().ok()?,
            fps: match c.frame_rate() {
                VideoFrameRateType::VIDEO_FPS_60 => 60,
                VideoFrameRateType::VIDEO_FPS_30 => 30,
            },
            margins: [top, bottom, left, right],
        })
    }
}

/// Largest size we inject; bigger ones cost the encoder more than they show.
const MAX_PIXELS: u32 = 1920 * 1080;

/// A source that ends (its program restarted) gets this long to come back before the
/// phone gets its display back.
const SOURCE_RETURN_TIMEOUT: Duration = Duration::from_secs(15);

/// The size to inject at, and its configuration index if the phone's session uses
/// another one: the largest the head unit offers in the phone's orientation, up to
/// `max_pixels`, or the phone's own.
fn best_size(
    sizes: &[Option<VideoSize>],
    phone: (u32, u32),
    index: u32,
    max_pixels: u32,
) -> (VideoSize, Option<u32>) {
    let current = sizes.get(index as usize).copied().flatten();
    // The phone's SPS has the last word on what is being decoded now.
    let current = current
        .filter(|c| (c.width, c.height) == phone)
        .unwrap_or(VideoSize {
            width: phone.0,
            height: phone.1,
            fps: 30,
            margins: [0; 4],
        });
    let pixels = |s: &VideoSize| s.width * s.height;
    let mut best = (current, None);
    let mut fits = pixels(&current) <= max_pixels;
    for (i, s) in sizes.iter().enumerate() {
        let Some(s) = s else { continue };
        if (s.width > s.height) == (phone.0 > phone.1)
            && pixels(s) <= max_pixels
            && (!fits || pixels(s) > pixels(&best.0))
        {
            best = (*s, Some(i as u32));
            fits = true;
        }
    }
    best
}

struct State {
    /// What the head unit offers, by configuration index (None: not understood).
    sizes: Vec<Option<VideoSize>>,
    /// The configuration index the phone's session uses.
    phone_index: u32,
    /// Largest size to inject (the caller's choice, at most MAX_PIXELS).
    max_pixels: u32,
    /// The size being injected, its configuration index if not the phone's, and whether
    /// we sent our own START for it.
    injected: Option<VideoSize>,
    injected_index: Option<u32>,
    own_start: bool,
    source: String,
    channel: Option<u8>,
    session_id: Option<i32>,
    max_unacked: u32,
    base_flags: u8,
    phone_codec_cfg: Option<Vec<u8>>,
    phone_dims: Option<(usize, usize)>,
    mode: Mode,
    /// Bumped on every mode change; a running injector stops when it differs.
    generation: u64,
    returning_since: Option<Instant>,
    /// Phone messages forwarded to the HU and not acknowledged yet.
    phone_outstanding: u32,
    /// Our messages sent to the HU and not acknowledged yet.
    ours_outstanding: u32,
    /// Is the current (possibly fragmented) phone message a media message, and
    /// is it being forwarded?
    cur_media: bool,
    cur_forward: bool,
    /// Part of a phone media message went to the head unit, the rest is to come.
    mid_message: bool,
    frames_sent: u64,
    phone_frames_dropped: u64,
    last_error: Option<String>,
    /// Latest DrivingStatusData.status from the head unit (bitmask), if any.
    driving_status: Option<i32>,
    /// The head unit's sensor source channel, where driving status arrives.
    sensor_channel: Option<u8>,
    /// Injection was asked for (POST enabled=true) and not since cancelled. Driving
    /// hands the screen back but keeps this, so injection resumes once parked again.
    wanted: bool,
    /// The head unit's input channel for the main touchscreen.
    touch_channel: Option<u8>,
}

/// DRIVE_STATUS_NO_VIDEO in the DrivingStatus bitmask.
const NO_VIDEO: i32 = 1;

impl State {
    fn new() -> Self {
        State {
            sizes: Vec::new(),
            phone_index: 0,
            max_pixels: MAX_PIXELS,
            injected: None,
            injected_index: None,
            own_start: false,
            source: String::new(),
            channel: None,
            session_id: None,
            max_unacked: 1,
            base_flags: ENCRYPTED,
            phone_codec_cfg: None,
            phone_dims: None,
            mode: Mode::Phone,
            generation: 0,
            returning_since: None,
            phone_outstanding: 0,
            ours_outstanding: 0,
            cur_media: false,
            cur_forward: true,
            mid_message: false,
            frames_sent: 0,
            phone_frames_dropped: 0,
            last_error: None,
            driving_status: None,
            sensor_channel: None,
            wanted: false,
            touch_channel: None,
        }
    }

    /// Forget the session: its channels, its sizes and any injection into it. An injector
    /// still running stops at its next frame.
    fn end_session(&mut self) {
        *self = State {
            source: std::mem::take(&mut self.source),
            max_pixels: self.max_pixels,
            generation: self.generation + 1,
            frames_sent: self.frames_sent,
            phone_frames_dropped: self.phone_frames_dropped,
            last_error: self.last_error.take(),
            ..State::new()
        };
    }

    /// Reset the window for a new injection. On the EV9, Start after a hand-back
    /// stalled 2 s for ACKs, most likely because messages of ours still counted
    /// from the earlier injection or hand-back (the replayed codec config, or
    /// frames of a session the phone has since restarted) are never acknowledged.
    /// Returns the (phone, ours) counts found, for the log.
    fn begin_injection(&mut self) -> (u32, u32) {
        let found = (self.phone_outstanding, self.ours_outstanding);
        self.ours_outstanding = 0;
        found
    }
}

static STATE: LazyLock<Mutex<State>> = LazyLock::new(|| Mutex::new(State::new()));
static WINDOW: LazyLock<Notify> = LazyLock::new(Notify::new);
static TO_HU: Mutex<Option<Sender<Packet>>> = Mutex::new(None);
static TO_PHONE: Mutex<Option<Sender<Packet>>> = Mutex::new(None);

#[derive(Serialize)]
pub struct Status {
    pub available: bool,
    pub mode: Mode,
    pub source: String,
    pub channel: Option<u8>,
    pub session_id: Option<i32>,
    pub max_unacked: u32,
    pub phone_dims: Option<(usize, usize)>,
    /// What the head unit offers, by configuration index.
    pub sizes: Vec<Option<VideoSize>>,
    /// The size last injected.
    pub injected: Option<VideoSize>,
    pub phone_outstanding: u32,
    pub ours_outstanding: u32,
    pub frames_sent: u64,
    pub phone_frames_dropped: u64,
    pub last_error: Option<String>,
    pub driving_status: Option<i32>,
    /// The head unit currently allows video (driving status known, no NO_VIDEO).
    pub video_allowed: bool,
    /// Injection was asked for: it runs whenever video is allowed (resumes after driving).
    pub wanted: bool,
}

fn lock() -> std::sync::MutexGuard<'static, State> {
    STATE.lock().unwrap_or_else(|e| e.into_inner())
}

pub fn set_source(source: &str) {
    lock().source = source.trim().to_string();
}

/// Called once per proxy at session start with the sender towards the *other*
/// side: the HeadUnit proxy's sender reaches the phone, the MobileDevice
/// proxy's sender reaches the head unit.
pub fn register_sender(proxy_type: ProxyType, tx: Sender<Packet>) {
    let slot = match proxy_type {
        ProxyType::HeadUnit => &TO_PHONE,
        ProxyType::MobileDevice => {
            // Before the new sender is there: a picture from the last session must not get
            // into this one, whose handshake it would break.
            lock().end_session();
            &TO_HU
        }
    };
    *slot.lock().unwrap_or_else(|e| e.into_inner()) = Some(tx);
}

/// New Android Auto session: find the main video channel and reset state.
pub fn register_from_sdr(msg: &ServiceDiscoveryResponse) {
    let main = msg.services.iter().find(|svc| {
        !svc.media_sink_service.video_configs.is_empty()
            && svc.media_sink_service.display_type() == DisplayType::DISPLAY_TYPE_MAIN
    });
    let sensors = msg
        .services
        .iter()
        .find(|svc| !svc.sensor_source_service.sensors.is_empty());
    // The main display's touchscreen (not a secondary one, not a touchpad).
    let touch = msg.services.iter().find(|svc| {
        svc.input_source_service
            .touchscreen
            .iter()
            .any(|t| !t.is_secondary())
            && svc.input_source_service.display_id() == 0
    });
    let mut st = lock();
    // A new session (car restarted, phone reconnected) starts on Android Auto.
    st.end_session();
    st.channel = main.map(|svc| svc.id() as u8);
    st.sizes = main.map_or_else(Vec::new, |svc| {
        let configs = svc.media_sink_service.video_configs.iter();
        configs.map(VideoSize::from_config).collect()
    });
    st.touch_channel = touch.map(|svc| svc.id() as u8);
    st.sensor_channel = sensors.map(|svc| svc.id() as u8);
    if let Some(ch) = st.channel {
        info!("{} main video channel <b>{:#04x}</>", NAME, ch);
    }
}

fn first_msg_id(pkt: &Packet) -> Option<u16> {
    if pkt.flags & FRAME_TYPE_FIRST != 0 && pkt.payload.len() >= 2 {
        Some(u16::from_be_bytes([pkt.payload[0], pkt.payload[1]]))
    } else {
        None
    }
}

/// Phone → HU packet on the phone-facing proxy. `Some(action)` overrides the
/// normal path.
pub fn on_phone_packet(pkt: &Packet) -> Option<PacketAction> {
    let mut st = lock();
    if st.channel != Some(pkt.channel) {
        return None;
    }
    let last = pkt.flags & FRAME_TYPE_LAST != 0;

    if let Some(id) = first_msg_id(pkt) {
        let data = &pkt.payload[2..];
        st.cur_media = false;
        if id == MEDIA_MESSAGE_START as u16 {
            if let Ok(start) = Start::parse_from_bytes(data) {
                info!(
                    "{} phone START session_id={} configuration={}",
                    NAME,
                    start.session_id(),
                    start.configuration_index()
                );
                st.session_id = Some(start.session_id());
                st.phone_index = start.configuration_index();
                st.phone_outstanding = 0;
            }
            return None;
        }
        let is_cfg = id == MEDIA_MESSAGE_CODEC_CONFIG as u16;
        if !(is_cfg || id == MEDIA_MESSAGE_DATA as u16) {
            return None;
        }
        st.cur_media = true;
        st.base_flags = pkt.flags & !FRAME_TYPE_MASK;
        if is_cfg && last {
            st.phone_codec_cfg = Some(pkt.payload.clone());
            st.phone_dims = crate::overlay::parse_sps_dimensions_annex_b(data);
        }
        st.cur_forward = match st.mode {
            Mode::Phone | Mode::Starting => true,
            Mode::Injecting => false,
            Mode::Returning => {
                let idr = !is_cfg && data.len() > 8 && has_nal(&data[8..], 5);
                let timed_out = st
                    .returning_since
                    .is_some_and(|t| t.elapsed() > RETURN_IDR_TIMEOUT);
                if idr || timed_out {
                    info!(
                        "{} phone {} after hand-back; phone video restored",
                        NAME,
                        if idr { "IDR arrived" } else { "IDR timed out" }
                    );
                    st.mode = Mode::Phone;
                    st.returning_since = None;
                }
                // A new codec config from the phone always goes through.
                idr || timed_out || is_cfg
            }
        };
    }

    if !st.cur_media {
        return None;
    }
    if st.cur_forward {
        st.mid_message = !last;
        if last {
            st.phone_outstanding += 1;
        }
        return None;
    }
    if last {
        st.phone_frames_dropped += 1;
        if let Some(session_id) = st.session_id {
            let flags = st.base_flags;
            let channel = pkt.channel;
            drop(st);
            send_to(&TO_PHONE, ack_packet(channel, flags, session_id, 1));
        }
    }
    Some(PacketAction::Drop)
}

/// HU → phone packet on the HU-facing proxy.
pub fn on_hu_packet(pkt: &mut Packet) -> Option<PacketAction> {
    let mut st = lock();
    if st.touch_channel == Some(pkt.channel) && st.mode == Mode::Injecting {
        drop(st);
        return on_touch_while_injecting(pkt);
    }
    if st.channel != Some(pkt.channel) {
        return None;
    }
    let id = first_msg_id(pkt)?;
    let data = &pkt.payload[2..];
    if id == MEDIA_MESSAGE_CONFIG as u16 {
        if let Ok(cfg) = MediaConfig::parse_from_bytes(data) {
            if cfg.has_max_unacked() {
                st.max_unacked = cfg.max_unacked().max(1);
                info!("{} HU max_unacked={}", NAME, st.max_unacked);
            }
        }
        return None;
    }
    if id == MEDIA_MESSAGE_VIDEO_FOCUS_REQUEST as u16 && st.mode == Mode::Injecting {
        warn!(
            "{} HU requested video focus while injecting (reverse camera?); forwarding",
            NAME
        );
        return None;
    }
    if id != MEDIA_MESSAGE_ACK as u16 {
        return None;
    }
    let Ok(mut ack) = Ack::parse_from_bytes(data) else {
        return None;
    };
    let n = if ack.has_ack() { ack.ack() } else { 1 };
    let to_phone = n.min(st.phone_outstanding);
    st.phone_outstanding -= to_phone;
    let ours = n - to_phone;
    if ours > 0 {
        st.ours_outstanding = st.ours_outstanding.saturating_sub(ours);
        WINDOW.notify_waiters();
    }
    if to_phone == 0 {
        return Some(PacketAction::Drop);
    }
    if ours > 0 {
        ack.set_ack(to_phone);
        if let Ok(mut payload) = ack.write_to_bytes() {
            payload.splice(0..0, (MEDIA_MESSAGE_ACK as u16).to_be_bytes());
            pkt.payload = payload;
        }
    }
    None
}

pub fn status() -> Status {
    let st = lock();
    Status {
        available: !st.source.is_empty()
            && st.channel.is_some()
            && st.session_id.is_some()
            && st.phone_dims.is_some(),
        mode: st.mode,
        source: st.source.clone(),
        channel: st.channel,
        session_id: st.session_id,
        max_unacked: st.max_unacked,
        phone_dims: st.phone_dims,
        sizes: st.sizes.clone(),
        injected: st.injected,
        phone_outstanding: st.phone_outstanding,
        ours_outstanding: st.ours_outstanding,
        frames_sent: st.frames_sent,
        phone_frames_dropped: st.phone_frames_dropped,
        last_error: st.last_error.clone(),
        driving_status: st.driving_status,
        video_allowed: video_allowed(st.driving_status),
        wanted: st.wanted,
    }
}

/// Is `channel` the head unit's sensor channel (driving status for the park gate)?
pub fn is_sensor_channel(channel: u8) -> bool {
    lock().sensor_channel == Some(channel)
}

fn video_allowed(driving_status: Option<i32>) -> bool {
    matches!(driving_status, Some(s) if s & NO_VIDEO == 0)
}

/// While injecting, touches on the main screen would land on a phone UI nobody
/// can see. Keep them from the phone, and let a tap (on release) hand the
/// screen back: the way out of full screen. Keys (rotary, buttons) still pass.
fn on_touch_while_injecting(pkt: &Packet) -> Option<PacketAction> {
    if first_msg_id(pkt)? != InputMessageId::INPUT_MESSAGE_INPUT_REPORT as u16 {
        return None;
    }
    let report = InputReport::parse_from_bytes(&pkt.payload[2..]).ok()?;
    if !report.touch_event.is_some() {
        return None;
    }
    if report.touch_event.action() == PointerAction::ACTION_UP {
        info!("{} tap on the head unit: back to Android Auto", NAME);
        let _ = set_enabled(false);
    }
    Some(PacketAction::Drop)
}

/// Driving status from the head unit's sensor batch. Hands the screen back to
/// the phone when the head unit stops allowing video, and takes it again when
/// video is allowed once more, if injection is still wanted.
pub fn on_driving_status(status: i32) {
    let mut st = lock();
    if st.driving_status == Some(status) {
        return;
    }
    st.driving_status = Some(status);
    let (mode, wanted) = (st.mode, st.wanted);
    drop(st);
    info!("{} driving status <b>{}</>", NAME, status);
    if status & NO_VIDEO != 0 {
        if matches!(mode, Mode::Starting | Mode::Injecting) {
            warn!(
                "{} head unit reports NO_VIDEO: handing back to the phone",
                NAME
            );
            let _ = stop();
        }
        return;
    }
    if !wanted {
        return;
    }
    match mode {
        Mode::Phone => resume(),
        // A hand-back is still waiting for the phone's IDR: resume after it.
        Mode::Returning => {
            tokio::spawn(async {
                let deadline = Instant::now() + RETURN_IDR_TIMEOUT + Duration::from_secs(1);
                while lock().mode == Mode::Returning && Instant::now() < deadline {
                    tokio::time::sleep(Duration::from_millis(50)).await;
                }
                let st = lock();
                let again = st.wanted && st.mode == Mode::Phone && video_allowed(st.driving_status);
                drop(st);
                if again {
                    resume();
                }
            });
        }
        Mode::Starting | Mode::Injecting => {}
    }
}

fn resume() {
    info!("{} video allowed again: resuming injection", NAME);
    if let Err(e) = start() {
        warn!("{} resume failed: {}", NAME, e);
        lock().last_error = Some(e);
    }
}

/// Switch injection on or off. Must be called from within a tokio runtime.
///
/// On while the head unit doesn't allow video (driving, or no driving status
/// yet) arms it: injection starts as soon as video is allowed. Off cancels that.
pub fn set_enabled(enable: bool) -> std::result::Result<Status, String> {
    let mut st = lock();
    st.wanted = enable;
    if !enable {
        drop(st);
        return stop();
    }
    if !st.source.is_empty() && !video_allowed(st.driving_status) {
        info!(
            "{} injection armed: starts when the head unit allows video (driving status {:?})",
            NAME, st.driving_status
        );
        drop(st);
        return Ok(status());
    }
    drop(st);
    start().inspect_err(|_| lock().wanted = false)
}

/// Largest size to inject from the next start on; None: the default.
pub fn set_max_pixels(max: Option<u32>) {
    lock().max_pixels = max.unwrap_or(MAX_PIXELS).min(MAX_PIXELS);
}

/// Put our stream on the main display now.
fn start() -> std::result::Result<Status, String> {
    let mut st = lock();
    {
        if matches!(st.mode, Mode::Starting | Mode::Injecting) {
            drop(st);
            return Ok(status());
        }
        if st.source.is_empty() {
            return Err("video_inject_source is not configured".into());
        }
        if !video_allowed(st.driving_status) {
            return Err(match st.driving_status {
                None => "the head unit has not sent a driving status yet".into(),
                Some(s) => {
                    format!("the head unit does not allow video (driving status {s}); park first")
                }
            });
        }
        let (Some(_), Some(_), Some((w, h))) = (st.channel, st.session_id, st.phone_dims) else {
            return Err(
                "no Android Auto video session yet (need main channel, START and codec config)"
                    .into(),
            );
        };
        st.mode = Mode::Starting;
        st.generation += 1;
        st.frames_sent = 0;
        st.phone_frames_dropped = 0;
        st.last_error = None;
        let gen = st.generation;
        let (size, index) = best_size(
            &st.sizes,
            (w as u32, h as u32),
            st.phone_index,
            st.max_pixels,
        );
        st.injected = Some(size);
        st.injected_index = index;
        let [mt, mb, ml, mr] = size.margins;
        let url = format!(
            "{}{}w={}&h={}&fps={}&mt={mt}&mb={mb}&ml={ml}&mr={mr}",
            st.source,
            if st.source.contains('?') { "&" } else { "?" },
            size.width,
            size.height,
            size.fps
        );
        info!("{} <green>starting</> {}", NAME, url);
        drop(st);
        tokio::spawn(run_injector(gen, url));
        Ok(status())
    }
}

/// Our first frame is ready: stop the phone's video and, if the phone uses another
/// size, start the better one. False if this injection was called off meanwhile.
async fn take_over(gen: u64) -> bool {
    {
        let mut st = lock();
        if st.generation != gen {
            return false;
        }
        match st.mode {
            Mode::Injecting => return true,
            Mode::Starting => st.mode = Mode::Injecting,
            _ => return false,
        }
    }
    // The phone's messages are dropped from the next one on. Let the rest of the
    // current one out first, and reach the queue: ours must not land inside it.
    let deadline = Instant::now() + Duration::from_millis(300);
    while lock().mid_message && Instant::now() < deadline {
        tokio::time::sleep(Duration::from_millis(2)).await;
    }
    tokio::time::sleep(Duration::from_millis(5)).await;

    let mut st = lock();
    if st.generation != gen || st.mode != Mode::Injecting {
        return false;
    }
    let (phone_unacked, ours_unacked) = st.begin_injection();
    let channel = st.channel.unwrap_or_default();
    let flags = st.base_flags;
    let session_id = st.session_id.unwrap_or_default();
    let (w, h) = st.phone_dims.unwrap_or_default();
    let index = st.injected_index;
    st.own_start = index.is_some();
    // Our START begins a new session for the head unit, which then may never
    // acknowledge the phone's last frames: do that ourselves, or they would
    // take up our window.
    let settled = match index {
        Some(_) => std::mem::take(&mut st.phone_outstanding),
        None => 0,
    };
    drop(st);
    info!(
        "{} <green>injecting</> (unacked at start: phone {}, ours {} reset to 0)",
        NAME, phone_unacked, ours_unacked
    );
    if let Some(index) = index {
        info!(
            "{} the phone uses {}x{}; starting configuration {} for full screen",
            NAME, w, h, index
        );
        send_to(&TO_HU, start_packet(channel, flags, session_id, index));
    }
    if settled > 0 {
        send_to(&TO_PHONE, ack_packet(channel, flags, session_id, settled));
    }
    true
}

/// Hand the main display back to the phone.
fn stop() -> std::result::Result<Status, String> {
    let mut st = lock();
    if st.mode == Mode::Starting {
        // The phone still has the display: nothing to hand back.
        st.mode = Mode::Phone;
        st.generation += 1;
    }
    if st.mode != Mode::Injecting {
        drop(st);
        return Ok(status());
    }
    st.mode = Mode::Returning;
    st.generation += 1;
    st.returning_since = Some(Instant::now());
    let channel = st.channel.unwrap_or_default();
    let flags = st.base_flags;
    let cfg = st.phone_codec_cfg.clone();
    // Back to the phone's size before its codec config.
    let restart = std::mem::take(&mut st.own_start)
        .then(|| start_packet(channel, flags, st.session_id.unwrap_or_default(), st.phone_index));
    if cfg.is_some() && ACK_CODEC_CONFIG {
        st.ours_outstanding += 1;
    }
    let (phone_unacked, ours_unacked) = (st.phone_outstanding, st.ours_outstanding);
    drop(st);
    info!(
        "{} handing video back to the phone (unacked: phone {}, ours {})",
        NAME, phone_unacked, ours_unacked
    );
    if let Some(p) = restart {
        send_to(&TO_HU, p);
    }
    if let Some(cfg) = cfg {
        for p in fragment(channel, flags, &cfg) {
            send_to(&TO_HU, p);
        }
    }
    // Ask the phone for an IDR: unsolicited focus native → projected.
    for focus in [
        VideoFocusMode::VIDEO_FOCUS_NATIVE,
        VideoFocusMode::VIDEO_FOCUS_PROJECTED,
    ] {
        send_to(&TO_PHONE, focus_packet(channel, flags, focus));
    }
    Ok(status())
}

fn send_to(slot: &Mutex<Option<Sender<Packet>>>, pkt: Packet) {
    let tx = slot.lock().unwrap_or_else(|e| e.into_inner()).clone();
    match tx {
        Some(tx) => {
            if let Err(e) = tx.try_send(pkt) {
                warn!("{} queue full or closed: {}", NAME, e);
            }
        }
        None => warn!("{} no sender registered", NAME),
    }
}

fn ack_packet(channel: u8, base_flags: u8, session_id: i32, n: u32) -> Packet {
    let mut ack = Ack::new();
    ack.set_session_id(session_id);
    ack.set_ack(n);
    let mut payload = ack.write_to_bytes().unwrap_or_default();
    payload.splice(0..0, (MEDIA_MESSAGE_ACK as u16).to_be_bytes());
    Packet {
        channel,
        flags: base_flags | FRAME_TYPE_FIRST | FRAME_TYPE_LAST,
        final_length: None,
        payload,
    }
}

fn start_packet(channel: u8, base_flags: u8, session_id: i32, index: u32) -> Packet {
    let mut start = Start::new();
    start.set_session_id(session_id);
    start.set_configuration_index(index);
    let mut payload = start.write_to_bytes().unwrap_or_default();
    payload.splice(0..0, (MEDIA_MESSAGE_START as u16).to_be_bytes());
    Packet {
        channel,
        flags: base_flags | FRAME_TYPE_FIRST | FRAME_TYPE_LAST,
        final_length: None,
        payload,
    }
}

fn focus_packet(channel: u8, base_flags: u8, focus: VideoFocusMode) -> Packet {
    let mut n = VideoFocusNotification::new();
    n.set_focus(focus);
    n.set_unsolicited(true);
    let mut payload = n.write_to_bytes().unwrap_or_default();
    payload.splice(
        0..0,
        (MEDIA_MESSAGE_VIDEO_FOCUS_NOTIFICATION as u16).to_be_bytes(),
    );
    Packet {
        channel,
        flags: base_flags | FRAME_TYPE_FIRST | FRAME_TYPE_LAST,
        final_length: None,
        payload,
    }
}

fn fragment(channel: u8, base_flags: u8, msg: &[u8]) -> Vec<Packet> {
    let first = DEFAULT_FIRST_FRAGMENT_PAYLOAD_BYTES;
    fragment_plain_payload(
        msg,
        PlainPayloadFragmentOptions {
            channel,
            base_flags,
            first_fragment_payload_bytes: first,
            continuation_fragment_payload_bytes: openauto_continuation_fragment_payload_bytes(
                first,
            ),
            first_final_length: u32::try_from(msg.len()).ok(),
        },
    )
}

/// NAL unit start offsets (after the start code) in an Annex-B buffer.
fn nal_starts(buf: &[u8]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i + 3 <= buf.len() {
        if buf[i] == 0 && buf[i + 1] == 0 && buf[i + 2] == 1 {
            out.push(i + 3);
            i += 3;
        } else {
            i += 1;
        }
    }
    out
}

fn has_nal(annex_b: &[u8], nal_type: u8) -> bool {
    nal_starts(annex_b)
        .into_iter()
        .any(|s| annex_b.get(s).is_some_and(|b| b & 0x1f == nal_type))
}

/// SPS + PPS NAL units of an access unit, each with a 4-byte start code.
fn sps_pps(au: &[u8]) -> Option<Vec<u8>> {
    let starts = nal_starts(au);
    let mut out = Vec::new();
    for (k, &s) in starts.iter().enumerate() {
        let t = au.get(s)? & 0x1f;
        if t == 7 || t == 8 {
            let mut end = starts.get(k + 1).map(|&n| n - 3).unwrap_or(au.len());
            while end > s && au[end - 1] == 0 {
                end -= 1; // drop the leading zero of a 4-byte start code
            }
            out.extend_from_slice(&[0, 0, 0, 1]);
            out.extend_from_slice(&au[s..end]);
        }
    }
    (!out.is_empty()).then_some(out)
}

/// Split complete access units off the front of `buf`, using AUD NAL units
/// (type 9) as boundaries. Returns the AUs; incomplete data stays in `buf`.
fn take_access_units(buf: &mut Vec<u8>) -> Vec<Vec<u8>> {
    let auds: Vec<usize> = nal_starts(buf)
        .into_iter()
        .filter(|&s| buf.get(s).is_some_and(|b| b & 0x1f == 9))
        .map(|s| {
            if s >= 4 && buf[s - 4] == 0 {
                s - 4
            } else {
                s - 3
            }
        })
        .collect();
    let mut aus = Vec::new();
    for w in auds.windows(2) {
        aus.push(buf[w[0]..w[1]].to_vec());
    }
    if let Some(&last) = auds.last() {
        buf.drain(..last);
    }
    aus
}

async fn run_injector(gen: u64, url: String) {
    let t0 = Instant::now();
    let mut lost = None;
    while let Err(e) = inject_loop(gen, &url, t0).await {
        let Some(since) = source_lost(gen, &e.to_string(), &mut lost) else {
            return;
        };
        if since.elapsed() > SOURCE_RETURN_TIMEOUT {
            error!("{} source stays away: back to Android Auto", NAME);
            let _ = set_enabled(false);
            return;
        }
        tokio::time::sleep(Duration::from_millis(300)).await;
    }
}

/// The source ended or refused. While our picture is up (the head unit keeps showing our
/// last frame), returns since when the source has been away, to ask it again; None if
/// this injection is over. `lost` is that time and the frames sent by then: more of them
/// mean the source had come back.
fn source_lost(gen: u64, error: &str, lost: &mut Option<(Instant, u64)>) -> Option<Instant> {
    let car_gone = (TO_HU.lock().unwrap_or_else(|e| e.into_inner()).as_ref())
        .is_none_or(|tx| tx.is_closed());
    let mut st = lock();
    if st.generation != gen {
        return None;
    }
    if car_gone {
        info!("{} the head unit is gone: injection ends", NAME);
        st.end_session();
        return None;
    }
    st.last_error = Some(error.into());
    if st.mode == Mode::Starting {
        error!("{} source failed: {}", NAME, error);
        st.mode = Mode::Phone;
        st.wanted = false;
        return None;
    }
    let since = match *lost {
        Some((since, frames)) if frames == st.frames_sent => since,
        _ => {
            warn!("{} source failed: {}; asking again", NAME, error);
            Instant::now()
        }
    };
    *lost = Some((since, st.frames_sent));
    Some(since)
}

fn still_current(gen: u64) -> bool {
    let st = lock();
    st.generation == gen && matches!(st.mode, Mode::Starting | Mode::Injecting)
}

/// Asks for `url`; returns the connection past the response's header, and what of the
/// body was read with it.
pub(crate) async fn http_get(
    url: &str,
) -> std::result::Result<(tokio::net::TcpStream, Vec<u8>), Box<dyn std::error::Error + Send + Sync>>
{
    let rest = url
        .strip_prefix("http://")
        .ok_or("source must be http://")?;
    let (host, path) = rest.split_at(rest.find('/').unwrap_or(rest.len()));
    let path = if path.is_empty() { "/" } else { path };
    let mut sock = tokio::net::TcpStream::connect(host).await?;
    sock.set_nodelay(true)?;
    sock.write_all(format!("GET {path} HTTP/1.0\r\nHost: {host}\r\n\r\n").as_bytes())
        .await?;

    let mut buf: Vec<u8> = Vec::with_capacity(1 << 20);
    let mut chunk = vec![0u8; 64 * 1024];
    // Skip the HTTP response header.
    loop {
        let n = sock.read(&mut chunk).await?;
        if n == 0 {
            return Err("source closed before headers".into());
        }
        buf.extend_from_slice(&chunk[..n]);
        if let Some(p) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            let status = String::from_utf8_lossy(&buf[..p])
                .lines()
                .next()
                .unwrap_or("")
                .to_string();
            if !status.contains(" 200") {
                return Err(format!("source answered: {status}").into());
            }
            buf.drain(..p + 4);
            return Ok((sock, buf));
        }
    }
}

async fn inject_loop(
    gen: u64,
    url: &str,
    t0: Instant,
) -> std::result::Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let (mut sock, mut buf) = http_get(url).await?;
    let mut chunk = vec![0u8; 64 * 1024];
    let mut last_cfg: Option<Vec<u8>> = None;
    loop {
        for au in take_access_units(&mut buf) {
            if !still_current(gen) {
                return Ok(());
            }
            let is_idr = has_nal(&au, 5);
            if last_cfg.is_none() {
                if !is_idr {
                    continue; // join at an IDR
                }
                if !take_over(gen).await {
                    return Ok(());
                }
            }
            if is_idr {
                if let Some(cfg) = sps_pps(&au) {
                    if last_cfg.as_ref() != Some(&cfg) {
                        let mut msg = (MEDIA_MESSAGE_CODEC_CONFIG as u16).to_be_bytes().to_vec();
                        msg.extend_from_slice(&cfg);
                        send_ours(gen, &msg, ACK_CODEC_CONFIG).await?;
                        info!("{} sent codec config ({} bytes)", NAME, cfg.len());
                        lock().last_error = None;
                        last_cfg = Some(cfg);
                    }
                }
            }
            let ts = t0.elapsed().as_micros() as u64;
            let mut msg = Vec::with_capacity(10 + au.len());
            msg.extend_from_slice(&(MEDIA_MESSAGE_DATA as u16).to_be_bytes());
            msg.extend_from_slice(&ts.to_be_bytes());
            msg.extend_from_slice(&au);
            send_ours(gen, &msg, true).await?;
            lock().frames_sent += 1;
        }
        let n = sock.read(&mut chunk).await?;
        if n == 0 {
            return Err("source ended".into());
        }
        buf.extend_from_slice(&chunk[..n]);
    }
}

/// Wait for a slot in the HU's unacked window, then send one message.
async fn send_ours(
    gen: u64,
    msg: &[u8],
    acked: bool,
) -> std::result::Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let waited = Instant::now();
    let (channel, flags) = loop {
        {
            let mut st = lock();
            if st.generation != gen || st.mode != Mode::Injecting {
                return Ok(());
            }
            if !acked || st.ours_outstanding < st.max_unacked {
                if acked {
                    st.ours_outstanding += 1;
                }
                break (st.channel.unwrap_or_default(), st.base_flags);
            }
        }
        if waited.elapsed() > Duration::from_secs(2) {
            // The HU stopped acknowledging; don't wedge forever.
            let mut st = lock();
            warn!(
                "{} no ACK from HU for 2 s (unacked: phone {}, ours {}); resetting window",
                NAME, st.phone_outstanding, st.ours_outstanding
            );
            st.ours_outstanding = 0;
        }
        let _ = tokio::time::timeout(Duration::from_millis(100), WINDOW.notified()).await;
    };
    let tx = TO_HU
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
        .ok_or("no sender to HU")?;
    for p in fragment(channel, flags, msg) {
        tx.send(p).await.map_err(|_| "HU queue closed")?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// For the tests that use the shared state: one at a time.
    static SHARED: tokio::sync::Mutex<()> = tokio::sync::Mutex::const_new(());

    #[tokio::test]
    async fn phone_video_stays_until_our_first_frame() {
        let _one = SHARED.lock().await;
        let packet = |flags| Packet {
            channel: 200,
            flags,
            final_length: None,
            payload: [&(MEDIA_MESSAGE_DATA as u16).to_be_bytes()[..], &[0; 20]].concat(),
        };
        let (first, last) = (packet(FRAME_TYPE_FIRST), packet(FRAME_TYPE_LAST));
        let gen = {
            let mut st = lock();
            st.channel = Some(200);
            st.mode = Mode::Starting;
            st.generation
        };
        // Starting: the phone's message goes through, here half of it so far.
        assert!(on_phone_packet(&first).is_none());
        let over = tokio::spawn(take_over(gen));
        tokio::time::sleep(Duration::from_millis(30)).await;
        assert_eq!(lock().mode, Mode::Injecting);
        assert!(!over.is_finished(), "waits for the rest of the message");
        assert!(on_phone_packet(&last).is_none());
        assert!(over.await.unwrap());
        // From the next message on, dropped.
        assert!(matches!(on_phone_packet(&first), Some(PacketAction::Drop)));
        // Called off while starting: the phone just keeps the display.
        lock().mode = Mode::Starting;
        stop().unwrap();
        let mut st = lock();
        assert_eq!(st.mode, Mode::Phone);
        st.channel = None;
        drop(st);
        assert!(!take_over(gen).await);
    }

    #[tokio::test]
    async fn a_picture_never_reaches_the_next_session() {
        let _shared = SHARED.lock().await;
        let injecting = || {
            let mut st = lock();
            st.end_session();
            st.channel = Some(2);
            st.mode = Mode::Injecting;
            st.wanted = true;
            st.max_unacked = 2;
            st.generation
        };
        // The car goes away: injection ends, without asking the source again.
        let (tx, rx) = tokio::sync::mpsc::channel(8);
        register_sender(ProxyType::MobileDevice, tx);
        let gen = injecting();
        drop(rx);
        let error = send_ours(gen, &[0, 0], true).await.unwrap_err().to_string();
        assert!(source_lost(gen, &error, &mut None).is_none());
        assert!(lock().mode == Mode::Phone && !lock().wanted);

        // The next session comes before the injector noticed.
        let gen = injecting();
        lock().ours_outstanding = 2;
        let (tx, mut rx) = tokio::sync::mpsc::channel(8);
        register_sender(ProxyType::MobileDevice, tx);
        send_ours(gen, &[0, 0], true).await.unwrap();
        assert!(rx.try_recv().is_err());
        assert!(lock().mode == Mode::Phone && !lock().wanted);
    }

    #[test]
    fn begin_injection_drops_stale_window_count() {
        let mut st = State::new();
        st.phone_outstanding = 2;
        st.ours_outstanding = 3;
        assert_eq!(st.begin_injection(), (2, 3));
        assert_eq!(st.ours_outstanding, 0);
        // Frames still owed to the phone keep their ACKs.
        assert_eq!(st.phone_outstanding, 2);
    }

    fn config(res: VideoCodecResolutionType, margin: u32) -> VideoConfiguration {
        let mut c = VideoConfiguration::new();
        c.set_codec_resolution(res);
        c.set_frame_rate(VideoFrameRateType::VIDEO_FPS_60);
        c.set_height_margin(margin);
        c
    }

    #[test]
    fn injects_at_the_head_units_best_size() {
        use VideoCodecResolutionType::*;
        // The EV9's offer (2026-12-18); the phone picked the second.
        let ev9: Vec<_> = [(VIDEO_1920x1080, 360), (VIDEO_1280x720, 240), (VIDEO_800x480, 156)]
            .map(|(r, m)| VideoSize::from_config(&config(r, m)))
            .to_vec();
        let (s, index) = best_size(&ev9, (1280, 720), 1, MAX_PIXELS);
        assert_eq!((s.width, s.height, s.fps), (1920, 1080, 60));
        assert_eq!(s.margins, [180, 180, 0, 0]);
        assert_eq!(index, Some(0));
        // Already there: no START of our own.
        assert_eq!(best_size(&ev9, (1920, 1080), 0, MAX_PIXELS), (s, None));
        // The smoother picture: 720p, also when the phone itself uses more or less.
        let hd = 1280 * 720;
        assert_eq!(best_size(&ev9, (1920, 1080), 0, hd).1, Some(1));
        assert_eq!(best_size(&ev9, (1280, 720), 1, hd).1, None);
        assert_eq!(best_size(&ev9, (800, 480), 2, hd).1, Some(1));
        // Nothing usable known: the phone's size, as before.
        let (s, index) = best_size(&[], (800, 480), 0, MAX_PIXELS);
        assert_eq!((s.width, s.height, s.fps, index), (800, 480, 30, None));
        // Not larger than 1080p, and never the other orientation.
        let odd: Vec<_> = [VIDEO_2560x1440, VIDEO_1080x1920, VIDEO_800x480]
            .map(|r| VideoSize::from_config(&config(r, 0)))
            .to_vec();
        assert_eq!(best_size(&odd, (800, 480), 2, MAX_PIXELS).1, None);
    }

    #[test]
    fn park_gate_allows_video_only_without_no_video() {
        assert!(!video_allowed(None));
        assert!(video_allowed(Some(0)));
        // EV9: D/N = 27, R = 31, both carry NO_VIDEO.
        assert!(!video_allowed(Some(27)));
        assert!(!video_allowed(Some(31)));
        // Restrictions other than NO_VIDEO still allow video.
        assert!(video_allowed(Some(2 | 8 | 16)));
    }

    #[test]
    fn enabling_while_driving_arms_it() {
        let _one = SHARED.blocking_lock();
        set_source("http://127.0.0.1:8080/api/car-video.h264");
        on_driving_status(31); // driving: NO_VIDEO set
        let st = set_enabled(true).expect("armed, not refused");
        assert!(st.wanted);
        assert_eq!(st.mode, Mode::Phone);
        let st = set_enabled(false).unwrap();
        assert!(!st.wanted);
        assert_eq!(st.mode, Mode::Phone);
    }

    #[test]
    fn splits_access_units_on_aud() {
        let mut buf = vec![
            0, 0, 0, 1, 9, 0xf0, 0, 0, 0, 1, 0x67, 1, 2, 0, 0, 0, 1, 0x68, 3, 0, 0, 1, 0x65, 4, 5,
            0, 0, 0, 1, 9, 0xf0, 0, 0, 1, 0x41, 6, 0, 0, 0, 1, 9,
        ];
        let aus = take_access_units(&mut buf);
        assert_eq!(aus.len(), 2);
        assert!(has_nal(&aus[0], 5));
        assert!(!has_nal(&aus[1], 5));
        assert_eq!(buf, vec![0, 0, 0, 1, 9]);
        assert_eq!(
            sps_pps(&aus[0]).unwrap(),
            vec![0, 0, 0, 1, 0x67, 1, 2, 0, 0, 0, 1, 0x68, 3]
        );
    }
}
