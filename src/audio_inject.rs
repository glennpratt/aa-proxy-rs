//! Audio injection: the sound to go with `video_inject.rs`, or without it.
//!
//! An app on the phone holds the car's sound the normal way: it takes audio focus and
//! plays near-silence, too quiet to hear (Android Auto sends nothing at all for samples
//! that are all zero). Android Auto sends that to the head unit's media channel, and this
//! puts another stream in its place (`audio_inject_source`). The head unit and the
//! phone keep their own session, window, focus, volume and ducking; nothing is added to
//! or taken from the channel, only samples change.
//!
//! Samples are only replaced while injection is on (POST /audio-inject) *and* the phone
//! sends that near-silence, so any other app's sound always comes through as it is.
//!
//! The source is raw PCM over HTTP: 48 kHz, 16 bit little endian, stereo, in real time.
//! Head units may also offer an AAC media channel. It is hidden from the phone while a
//! source is configured, as there are no samples to replace in it.

use crate::mitm::protos::MediaMessageId::*;
use crate::mitm::protos::*;
use crate::mitm::{Packet, FRAME_TYPE_FIRST};
use serde::Serialize;
use simplelog::*;
use std::collections::VecDeque;
use std::sync::{LazyLock, Mutex};
use std::time::Duration;
use tokio::io::AsyncReadExt;

const NAME: &str = "<i><bright-black> audio-inject: </>";

/// Samples up to this (of 32767) count as silence.
const QUIET: u16 = 4;

/// One stereo sample.
type Frame = [u8; 4];
const RATE: usize = 48_000;
const fn ms(n: usize) -> usize {
    n * RATE / 1000
}

/// Sound to have in hand before (re)starting: the source sends 20 ms at a time.
const START: usize = ms(40);
/// What should be left over at the lowest point: at least this; more after running dry,
/// as the phone's packets then come unevenly, and slowly less again while all is well.
const SPARE: usize = ms(15);
const MORE: usize = ms(25);
const MOST: usize = ms(165);
const LESS: usize = ms(1);
/// How long the lowest point is watched before it is trusted.
const WATCH: usize = ms(3000);
/// More than this in hand is never needed: something stalled. Skip ahead.
const TOO_MUCH: usize = ms(500);
/// While there is too much in hand, one frame in this many is skipped (0.8 %).
const SKIP_EVERY: usize = 128;
/// How long the phone must have been silent before its silence is ours to fill, so that
/// the zeros around another app's sound stay zeros.
const SILENT_FIRST: usize = ms(100);

/// Holds the source's sound between its clock and the phone's. The phone's packets come in
/// bursts over Wi-Fi; what is in hand settles at just enough for the bursts there are.
struct Buffer {
    frames: VecDeque<Frame>,
    spare: usize,
    playing: bool,
    /// Lowest level since `watched` began, and how much was played since.
    lowest: usize,
    watched: usize,
    /// Frames to skip, spread out, to get rid of delay that isn't needed.
    surplus: usize,
    since_skip: usize,
    underruns: u64,
}

impl Default for Buffer {
    fn default() -> Self {
        Buffer {
            frames: VecDeque::new(),
            spare: SPARE,
            playing: false,
            lowest: usize::MAX,
            watched: 0,
            surplus: 0,
            since_skip: 0,
            underruns: 0,
        }
    }
}

impl Buffer {
    fn push(&mut self, pcm: impl IntoIterator<Item = Frame>) {
        self.frames.extend(pcm);
        if self.frames.len() > TOO_MUCH {
            let drop = self.frames.len() - START - self.spare;
            self.frames.drain(..drop);
            self.watch();
            self.surplus = 0;
        }
    }

    fn watch(&mut self) {
        self.lowest = usize::MAX;
        self.watched = 0;
    }

    /// Fills `out` (whole frames, silent) with sound, as far as there is some.
    fn fill(&mut self, out: &mut [u8]) {
        if !self.playing {
            // At first at once, then with what turned out to be needed.
            let extra = if self.underruns == 0 { 0 } else { self.spare };
            if self.frames.len() < START.max(out.len() / 4) + extra {
                return;
            }
            self.playing = true;
            self.surplus = 0;
            self.watch();
        }
        for o in out.chunks_exact_mut(4) {
            let Some(f) = self.frames.pop_front() else {
                self.playing = false; // and wait for START again
                self.underruns += 1;
                self.spare = (self.spare + MORE).min(MOST);
                return;
            };
            o.copy_from_slice(&f);
            self.since_skip += 1;
            if self.surplus > 0 && self.since_skip >= SKIP_EVERY {
                self.since_skip = 0;
                self.surplus -= 1;
                self.frames.pop_front();
            }
        }
        self.lowest = self.lowest.min(self.frames.len());
        self.watched += out.len() / 4;
        if self.watched >= WATCH {
            self.surplus = self.lowest.saturating_sub(self.spare);
            self.spare = (self.spare - LESS).max(SPARE);
            self.watch();
        }
    }
}

#[derive(Default)]
struct State {
    source: String,
    /// The head unit's PCM media channels.
    channels: Vec<u8>,
    enabled: bool,
    /// Bumped to stop the reader.
    generation: u64,
    connected: bool,
    buffer: Buffer,
    /// The current phone message (it may come in fragments) is sound.
    cur_sound: bool,
    /// The last bytes of a fragment that ended inside a frame.
    odd: usize,
    /// How long the phone has been silent, in frames.
    silent: usize,
    /// Reported once per change.
    filling: bool,
    filled: u64,
    last_error: Option<String>,
}

static STATE: LazyLock<Mutex<State>> = LazyLock::new(Default::default);

fn lock() -> std::sync::MutexGuard<'static, State> {
    STATE.lock().unwrap_or_else(|e| e.into_inner())
}

#[derive(Serialize)]
pub struct Status {
    /// The head unit has a channel for it. The phone may still have to start its sound.
    pub available: bool,
    pub enabled: bool,
    /// Our sound is what plays now.
    pub filling: bool,
    pub connected: bool,
    pub source: String,
    pub channels: Vec<u8>,
    pub buffered_ms: usize,
    pub underruns: u64,
    pub filled_ms: u64,
    pub last_error: Option<String>,
}

pub fn status() -> Status {
    let st = lock();
    Status {
        available: !st.source.is_empty() && !st.channels.is_empty(),
        enabled: st.enabled,
        filling: st.filling,
        connected: st.connected,
        source: st.source.clone(),
        channels: st.channels.clone(),
        buffered_ms: st.buffer.frames.len() * 1000 / RATE,
        underruns: st.buffer.underruns,
        filled_ms: st.filled * 1000 / RATE as u64,
        last_error: st.last_error.clone(),
    }
}

pub fn set_source(source: &str) {
    lock().source = source.trim().to_string();
}

/// Is this service a media sound channel whose samples we can replace?
fn is_pcm_media(svc: &Service) -> bool {
    let sink = &svc.media_sink_service;
    is_media(svc)
        && sink.available_type() == MediaCodecType::MEDIA_CODEC_AUDIO_PCM
        && !sink.audio_configs.is_empty()
        && sink.audio_configs.iter().all(|c| {
            (c.sampling_rate(), c.number_of_bits(), c.number_of_channels()) == (RATE as u32, 16, 2)
        })
}

fn is_media(svc: &Service) -> bool {
    svc.media_sink_service.is_some()
        && svc.media_sink_service.has_audio_type()
        && svc.media_sink_service.audio_type() == AudioStreamType::AUDIO_STREAM_MEDIA
}

/// New Android Auto session: find the media channel, and hide the ones that aren't PCM.
/// Without a source, or without a usable channel, the head unit's list stays as it is.
pub fn register_from_sdr(msg: &mut ServiceDiscoveryResponse) {
    let mut st = lock();
    st.channels = msg
        .services
        .iter()
        .filter(|s| is_pcm_media(s))
        .map(|s| s.id() as u8)
        .collect();
    st.cur_sound = false;
    st.silent = 0;
    st.filling = false;
    if st.source.is_empty() || st.channels.is_empty() {
        return;
    }
    let before = msg.services.len();
    msg.services.retain(|s| !is_media(s) || is_pcm_media(s));
    info!(
        "{} media sound channels {:?}; {} others hidden",
        NAME,
        st.channels,
        before - msg.services.len()
    );
}

/// Phone → HU packet on the phone-facing proxy: replaces silence, in place.
pub fn on_phone_packet(pkt: &mut Packet) {
    let mut guard = lock();
    let st = &mut *guard;
    if !st.channels.contains(&pkt.channel) {
        return;
    }
    let mut start = 0;
    if pkt.flags & FRAME_TYPE_FIRST != 0 {
        if pkt.payload.len() < 2 {
            return;
        }
        let id = u16::from_be_bytes([pkt.payload[0], pkt.payload[1]]);
        st.cur_sound = id == MEDIA_MESSAGE_DATA as u16;
        st.odd = 0;
        start = 10; // message id and timestamp
    }
    if !st.cur_sound || pkt.payload.len() <= start {
        return;
    }
    let pcm = &mut pkt.payload[start..];
    // A frame cut in two by a fragment border stays silent; that is one sample.
    let skip = (4 - st.odd) % 4;
    st.odd = (st.odd + pcm.len()) % 4;
    let Some(pcm) = pcm.get_mut(skip..) else { return };
    let whole = pcm.len() / 4 * 4;
    let quiet = |s: &[u8]| i16::from_le_bytes([s[0], s[1]]).unsigned_abs() <= QUIET;
    if !pcm[..whole].chunks_exact(2).all(quiet) {
        st.silent = 0;
        set_filling(st, false);
        return;
    }
    let ready = st.silent >= SILENT_FIRST;
    st.silent = st.silent.saturating_add(whole / 4);
    if !st.enabled || !ready {
        return;
    }
    st.buffer.fill(&mut pcm[..whole]);
    st.filled += (whole / 4) as u64;
    set_filling(st, true);
}

fn set_filling(st: &mut State, filling: bool) {
    if st.filling != filling {
        st.filling = filling;
        info!(
            "{} {}",
            NAME,
            if filling { "the phone is silent: <green>our sound</> plays" } else { "the phone's own sound plays" }
        );
    }
}

/// Switches injection on or off. Must be called from within a tokio runtime.
pub fn set_enabled(enable: bool) -> std::result::Result<Status, String> {
    let mut st = lock();
    if enable && st.source.is_empty() {
        return Err("audio_inject_source is not configured".into());
    }
    if st.enabled != enable {
        info!("{} {}", NAME, if enable { "<green>on</>" } else { "off" });
        st.enabled = enable;
        st.generation += 1;
        st.buffer = Buffer::default();
        st.connected = false;
        st.filled = 0;
        st.last_error = None;
        set_filling(&mut st, false);
        if enable {
            tokio::spawn(run(st.generation, st.source.clone()));
        }
    }
    drop(st);
    Ok(status())
}

/// Reads the source until switched off, connecting again when it ends.
async fn run(gen: u64, url: String) {
    loop {
        let result = read(gen, &url).await;
        {
            let mut st = lock();
            if st.generation != gen {
                return;
            }
            st.connected = false;
            if let Err(e) = result {
                let e = e.to_string();
                if st.last_error.as_ref() != Some(&e) {
                    warn!("{} source: {}", NAME, e);
                    st.last_error = Some(e);
                }
            }
        }
        tokio::time::sleep(Duration::from_millis(500)).await;
    }
}

async fn read(
    gen: u64,
    url: &str,
) -> std::result::Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let (mut sock, mut buf) = crate::video_inject::http_get(url).await?;
    let mut chunk = vec![0u8; 16 * 1024];
    loop {
        {
            let mut st = lock();
            if st.generation != gen {
                return Ok(());
            }
            st.connected = true;
            st.last_error = None;
            let whole = buf.len() / 4 * 4;
            let frames = buf[..whole].chunks_exact(4).map(|c| [c[0], c[1], c[2], c[3]]);
            st.buffer.push(frames);
            buf.drain(..whole);
        }
        // The source sends all the time, silence too; quiet for this long means it's gone.
        let n = tokio::time::timeout(Duration::from_secs(5), sock.read(&mut chunk)).await??;
        if n == 0 {
            return Err("source ended".into());
        }
        buf.extend_from_slice(&chunk[..n]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mitm::FRAME_TYPE_LAST;

    fn sound(from: usize, n: usize) -> impl Iterator<Item = Frame> {
        (from..from + n).map(|i| (i as u32 | 0x8000_0000).to_le_bytes())
    }

    fn at(out: &[u8], i: usize) -> u32 {
        u32::from_le_bytes(out[i * 4..i * 4 + 4].try_into().unwrap()) & 0x7fff_ffff
    }

    #[test]
    fn waits_for_enough_then_plays_in_order() {
        let mut b = Buffer::default();
        let mut out = vec![0; ms(20) * 4];
        b.push(sound(0, START - 1));
        b.fill(&mut out);
        assert!(out.iter().all(|&x| x == 0));
        b.push(sound(START - 1, ms(20)));
        b.fill(&mut out);
        assert_eq!((at(&out, 0), at(&out, 1), at(&out, ms(20) - 1)), (0, 1, ms(20) as u32 - 1));
    }

    #[test]
    fn runs_dry_once_then_keeps_more_in_hand() {
        // The phone sends five packets of 20 ms at a time, every 100 ms.
        let mut b = Buffer::default();
        let mut next = 0;
        let mut dry = Vec::new();
        for _ in 0..100 {
            b.push(sound(next, ms(100)));
            next += ms(100);
            for _ in 0..5 {
                b.fill(&mut vec![0; ms(20) * 4]);
            }
            dry.push(b.underruns);
        }
        assert!(b.underruns <= 2, "{} times", b.underruns);
        assert_eq!(dry[20], dry[99], "settled");
    }

    #[test]
    fn copes_with_uneven_packets() {
        // A phone that is busy: every so often nothing for 150 ms, then all at once.
        let mut b = Buffer::default();
        let (mut next, mut late, mut seed) = (0, 0, 7u32);
        let mut runs = [0; 2];
        for i in 0..50 * 120 {
            b.push(sound(next, ms(20)));
            next += ms(20);
            late += 1;
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
            if late < 8 && (late > 1 || (seed >> 16) % 40 == 0) {
                continue;
            }
            for _ in 0..std::mem::take(&mut late) {
                b.fill(&mut vec![0; ms(20) * 4]);
            }
            runs[i / (50 * 60)] = b.underruns;
        }
        assert!(runs[0] <= 8, "{runs:?}");
        assert!(runs[1] - runs[0] <= 3, "{runs:?}");
    }

    #[test]
    fn gets_rid_of_delay_that_is_not_needed() {
        let mut b = Buffer::default();
        b.push(sound(0, ms(300)));
        let mut next = ms(300);
        for _ in 0..50 * 90 {
            b.fill(&mut vec![0; ms(20) * 4]);
            b.push(sound(next, ms(20)));
            next += ms(20);
        }
        assert_eq!(b.underruns, 0);
        assert!(b.frames.len() <= SPARE + ms(20) + 1, "{}", b.frames.len());
        // After a stall, at once.
        b.push(sound(next, ms(2000)));
        assert_eq!(b.frames.len(), START + SPARE);
    }

    fn media(id: i32, codec: MediaCodecType, kind: AudioStreamType) -> Service {
        let mut c = AudioConfiguration::new();
        c.set_sampling_rate(48000);
        c.set_number_of_bits(16);
        c.set_number_of_channels(2);
        let mut s = Service::new();
        s.set_id(id);
        let sink = s.media_sink_service.mut_or_insert_default();
        sink.set_available_type(codec);
        sink.set_audio_type(kind);
        sink.audio_configs.push(c);
        s
    }

    /// One test, as the state is shared.
    #[test]
    fn fills_only_silence_on_the_media_channel() {
        use AudioStreamType::*;
        use MediaCodecType::*;
        let mut sdr = ServiceDiscoveryResponse::new();
        // Like the EV9.
        sdr.services.push(media(4, MEDIA_CODEC_AUDIO_PCM, AUDIO_STREAM_MEDIA));
        sdr.services.push(media(5, MEDIA_CODEC_AUDIO_PCM, AUDIO_STREAM_GUIDANCE));
        sdr.services.push(media(18, MEDIA_CODEC_AUDIO_AAC_LC_ADTS, AUDIO_STREAM_MEDIA));
        sdr.services.push(media(19, MEDIA_CODEC_AUDIO_AAC_LC_ADTS, AUDIO_STREAM_GUIDANCE));
        let ids = |m: &ServiceDiscoveryResponse| m.services.iter().map(|s| s.id()).collect::<Vec<_>>();
        register_from_sdr(&mut sdr);
        assert_eq!(ids(&sdr), [4, 5, 18, 19], "nothing changes without a source");
        set_source("http://x/");
        register_from_sdr(&mut sdr);
        assert_eq!(ids(&sdr), [4, 5, 19]);
        {
            let mut st = lock();
            st.enabled = true;
            st.silent = SILENT_FIRST;
            st.buffer.push(sound(0, ms(200)));
        }
        let packet = |channel, flags, head: &[u8], pcm: &[u8]| Packet {
            channel,
            flags,
            final_length: None,
            payload: [head, pcm].concat(),
        };
        let head = [0, 0, 1, 2, 3, 4, 5, 6, 7, 8];
        let whole = FRAME_TYPE_FIRST | FRAME_TYPE_LAST;
        // Silence is filled; the timestamp and length stay.
        let mut p = packet(4, whole, &head, &[2, 0, 0xfe, 0xff].repeat(100));
        on_phone_packet(&mut p);
        assert_eq!((&p.payload[..10], p.payload.len()), (&head[..], 410));
        assert_eq!((at(&p.payload[10..], 0), at(&p.payload[10..], 99)), (0, 99));
        // A message in two fragments, cut inside a frame: that one stays silent.
        let mut a = packet(4, FRAME_TYPE_FIRST, &head, &[0; 402]);
        let mut b = packet(4, FRAME_TYPE_LAST, &[], &[0; 398]);
        on_phone_packet(&mut a);
        on_phone_packet(&mut b);
        assert_eq!(at(&a.payload[10..], 99), 199);
        assert_eq!((&a.payload[410..], &b.payload[..2]), (&[0, 0][..], &[0, 0][..]));
        assert_eq!(at(&b.payload[2..], 0), 200);
        // Navigation's channel, and messages that aren't sound, are left alone.
        for (ch, id) in [(5, 0), (4, 0x80)] {
            let mut p = packet(ch, whole, &[id, 1, 0, 0, 0, 0, 0, 0, 0, 0], &[0; 40]);
            on_phone_packet(&mut p);
            assert!(p.payload[10..].iter().all(|&x| x == 0));
        }
        // Another app's sound goes through, and so does the silence right after it.
        let mut p = packet(4, whole, &head, &[7; 400]);
        on_phone_packet(&mut p);
        assert_eq!(p.payload[10..], [7; 400]);
        let mut p = packet(4, whole, &head, &[0; 400]);
        on_phone_packet(&mut p);
        assert_eq!(p.payload[10..], [0; 400]);
        *lock() = State::default();
    }
}
