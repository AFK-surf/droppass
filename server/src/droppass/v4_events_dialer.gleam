//// Optional background SSE dialer for AFK ID `GET /internal/events/stream`.
//// Only added to the supervisor tree when `DROPPASS_AFK_ID_EVENTS_URL` is configured;
//// zero overhead when unset. Reconnects with `Last-Event-ID: <cursor>`, uses the
//// stateful `v4_afk_events.feed_sse` parser so incomplete chunks never drop events,
//// enforces a 90-second liveness timeout (AFK ID sends keepalives every 25s) so
//// black-holed connections are cancelled and re-dialed, and drains
//// `v4_afk_events.process_retry_vaults` with exponential backoff both between
//// reconnects and on idle SSE poll ticks.

import droppass/sync_events.{type Bus}
import droppass/v4_afk_events
import droppass/v4_approvals
import gleam/erlang/process
import gleam/int
import gleam/io
import gleam/list
import gleam/option.{None, Some}
import gleam/otp/actor
import gleam/otp/supervision
import open_loop/storage/port.{type Storage}
import utc_time

const reconnect_delay_ms = 5000

const sse_poll_timeout_ms = 5000

pub const sse_liveness_timeout_seconds = 90

fn monotonic_seconds() -> Int {
  // OTP rounds down even when its monotonic clock is negative.
  let assert Ok(seconds) = int.floor_divide(utc_time.monotonic_ms(), 1000)
  seconds
}

pub type DialerConfig {
  DialerConfig(events_url: String, bearer_token: String)
}

pub fn should_reconnect_sse(now_unix: Int, last_activity_at: Int) -> Bool {
  now_unix - last_activity_at >= sse_liveness_timeout_seconds
}

pub fn supervised(
  storage: Storage,
  bus: Bus,
  config: DialerConfig,
) -> supervision.ChildSpecification(process.Pid) {
  supervision.worker(fn() {
    let pid = process.spawn(fn() { loop(storage, bus, config) })
    Ok(actor.Started(pid:, data: pid))
  })
}

fn drain_retries(storage: Storage, bus: Bus) -> Int {
  let now = monotonic_seconds()
  case v4_afk_events.process_retry_vaults(storage, utc_time.now_seconds()) {
    Ok(#(_, disconnected)) ->
      list.each(disconnected, fn(pair) {
        v4_approvals.broadcast_disconnect(bus, pair.0, pair.1)
      })
    Error(reason) ->
      io.println_error("droppass-v4: retry_vaults drain failed: " <> reason)
  }
  now
}

fn maybe_drain_retries(storage: Storage, bus: Bus, last_drain_at: Int) -> Int {
  let now = monotonic_seconds()
  case now - last_drain_at >= 5 {
    True -> drain_retries(storage, bus)
    False -> last_drain_at
  }
}

fn loop(storage: Storage, bus: Bus, config: DialerConfig) -> Nil {
  let last_drain_at = drain_retries(storage, bus)
  let last_seq = case v4_afk_events.read_cursor(storage) {
    Ok(#(seq, _)) -> seq
    Error(_) -> 0
  }
  let _ = stream_once(storage, bus, config, last_seq, last_drain_at)
  let _ = drain_retries(storage, bus)
  process.sleep(reconnect_delay_ms)
  loop(storage, bus, config)
}

fn stream_once(
  storage: Storage,
  bus: Bus,
  config: DialerConfig,
  last_seq: Int,
  last_drain_at: Int,
) -> Nil {
  case
    open_sse_stream(
      config.events_url,
      config.bearer_token,
      int.to_string(last_seq),
    )
  {
    Error(reason) -> {
      io.println_error("droppass-v4: SSE connect failed: " <> reason)
      Nil
    }
    Ok(req_id) -> {
      let now = monotonic_seconds()
      consume(
        storage,
        bus,
        req_id,
        v4_afk_events.new_sse_parser(),
        now,
        last_drain_at,
      )
    }
  }
}

fn consume(
  storage: Storage,
  bus: Bus,
  req_id: HttpReqId,
  parser: v4_afk_events.SseParser,
  last_activity_at: Int,
  last_drain_at: Int,
) -> Nil {
  case next_sse_chunk(req_id, sse_poll_timeout_ms) {
    SseChunk(<<>>) -> {
      let now = monotonic_seconds()
      let next_drain = maybe_drain_retries(storage, bus, last_drain_at)
      case should_reconnect_sse(now, last_activity_at) {
        True -> {
          cancel_sse_stream(req_id)
          io.println_error(
            "droppass-v4: SSE liveness timeout (reconnecting from saved cursor)",
          )
        }
        False ->
          consume(storage, bus, req_id, parser, last_activity_at, next_drain)
      }
    }
    SseChunk(bytes) -> {
      // Any non-empty frame (including AFK ID `:keepalive` comments) proves liveness.
      // Buffer raw bytes so multi-byte UTF-8 split across TCP chunks is never rejected.
      let next_activity = monotonic_seconds()
      case v4_afk_events.feed_sse_bytes(parser, bytes) {
        Error(reason) -> {
          cancel_sse_stream(req_id)
          io.println_error(
            "droppass-v4: SSE parse error (cursor preserved): " <> reason,
          )
        }
        Ok(#(events, next_parser)) ->
          case apply_all(storage, bus, events) {
            Ok(_) -> {
              let next_drain = maybe_drain_retries(storage, bus, last_drain_at)
              consume(
                storage,
                bus,
                req_id,
                next_parser,
                next_activity,
                next_drain,
              )
            }
            Error(reason) -> {
              cancel_sse_stream(req_id)
              io.println_error(
                "droppass-v4: SSE apply failed (cursor preserved): " <> reason,
              )
            }
          }
      }
    }
    SseEnd -> Nil
  }
}

fn apply_all(
  storage: Storage,
  bus: Bus,
  events: List(v4_afk_events.AfkEvent),
) -> Result(Nil, String) {
  case events {
    [] -> Ok(Nil)
    [evt, ..rest] ->
      case v4_afk_events.process_event(storage, evt) {
        Error(reason) -> Error(reason)
        Ok(v4_afk_events.SkippedStale) -> apply_all(storage, bus, rest)
        Ok(v4_afk_events.Processed(_, _, disconnected)) -> {
          case evt.sub {
            Some(sub) ->
              list.each(disconnected, fn(vid) {
                v4_approvals.broadcast_disconnect(bus, vid, sub)
              })
            None -> Nil
          }
          apply_all(storage, bus, rest)
        }
      }
  }
}

type HttpReqId

type SseMsg {
  SseChunk(BitArray)
  SseEnd
}

@external(erlang, "droppass_v4_sse_ffi", "open")
fn open_sse_stream(
  url: String,
  bearer: String,
  last_event_id: String,
) -> Result(HttpReqId, String)

@external(erlang, "droppass_v4_sse_ffi", "next")
fn next_sse_chunk(req_id: HttpReqId, timeout_ms: Int) -> SseMsg

@external(erlang, "droppass_v4_sse_ffi", "cancel")
fn cancel_sse_stream(req_id: HttpReqId) -> Nil
