//// Optional background SSE dialer for AFK ID `GET /internal/events/stream`.
//// Only added to the supervisor tree when `DROPPASS_AFK_ID_EVENTS_URL` is configured;
//// zero overhead when unset. Reconnects with `Last-Event-ID: <cursor>` and uses the
//// stateful `v4_afk_events.feed_sse` parser so incomplete chunks never drop events.

import droppass/sync_events.{type Bus}
import droppass/v4_afk_events
import droppass/v4_approvals
import gleam/bit_array
import gleam/erlang/process
import gleam/int
import gleam/io
import gleam/list
import gleam/option.{None, Some}
import gleam/otp/actor
import gleam/otp/supervision
import open_loop/storage/port.{type Storage}

const reconnect_delay_ms = 5_000

pub type DialerConfig {
  DialerConfig(events_url: String, bearer_token: String)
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

fn loop(storage: Storage, bus: Bus, config: DialerConfig) -> Nil {
  let last_seq = case v4_afk_events.read_cursor(storage) {
    Ok(#(seq, _)) -> seq
    Error(_) -> 0
  }
  let _ = stream_once(storage, bus, config, last_seq)
  process.sleep(reconnect_delay_ms)
  loop(storage, bus, config)
}

fn stream_once(storage: Storage, bus: Bus, config: DialerConfig, last_seq: Int) -> Nil {
  case open_sse_stream(config.events_url, config.bearer_token, int.to_string(last_seq)) {
    Error(reason) -> {
      io.println_error("droppass-v4: SSE connect failed: " <> reason)
      Nil
    }
    Ok(req_id) -> consume(storage, bus, req_id, v4_afk_events.new_sse_parser())
  }
}

fn consume(
  storage: Storage,
  bus: Bus,
  req_id: HttpReqId,
  parser: v4_afk_events.SseParser,
) -> Nil {
  case next_sse_chunk(req_id, 30_000) {
    SseChunk(bytes) ->
      case bit_array.to_string(bytes) {
        Error(_) -> {
          cancel_sse_stream(req_id)
          io.println_error("droppass-v4: invalid UTF-8 in SSE stream")
        }
        Ok(chunk) ->
          case v4_afk_events.feed_sse(parser, chunk) {
            Error(reason) -> {
              cancel_sse_stream(req_id)
              io.println_error("droppass-v4: SSE parse error (cursor preserved): " <> reason)
            }
            Ok(#(events, next_parser)) ->
              case apply_all(storage, bus, events) {
                Ok(_) -> consume(storage, bus, req_id, next_parser)
                Error(reason) -> {
                  cancel_sse_stream(req_id)
                  io.println_error("droppass-v4: SSE apply failed (cursor preserved): " <> reason)
                }
              }
          }
      }
    SseEnd -> Nil
  }
}

fn apply_all(storage: Storage, bus: Bus, events: List(v4_afk_events.AfkEvent)) -> Result(Nil, String) {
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
fn open_sse_stream(url: String, bearer: String, last_event_id: String) -> Result(HttpReqId, String)

@external(erlang, "droppass_v4_sse_ffi", "next")
fn next_sse_chunk(req_id: HttpReqId, timeout_ms: Int) -> SseMsg

@external(erlang, "droppass_v4_sse_ffi", "cancel")
fn cancel_sse_stream(req_id: HttpReqId) -> Nil
