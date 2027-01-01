//// Consumer for AFK ID `GET /internal/events/stream` SSE events.
//// - Stateful cross-chunk `SseParser` (never silently drops malformed events).
//// - Monotonic S3 cursor (`v4/afk_events/cursor`); per-vault write failures are
////   queued to `v4/afk_events/retry_vaults` so one broken vault never stalls others (P2-D).
//// - Maintains `v4/org_members/<sha256(org_id)>` on `member.enrolled` / `member.updated` /
////   `member.removed`.
//// - `session.revoked` revokes matching `afk_sid` AND falls back to revoking sessions
////   without `afk_sid` + setting `revoked_before` cutoff (P1-F).

import droppass/v4_afk_auth.{Active, Deleted, Suspended}
import droppass/v4_store
import gleam/bit_array
import gleam/dynamic/decode
import gleam/int
import gleam/json
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import open_loop/storage/port.{type Storage}

const cursor_path = "v4/afk_events/cursor"
const retry_vaults_path = "v4/afk_events/retry_vaults"
const max_cursor_retries = 8
const max_sse_buffer_bytes = 262_144

@external(erlang, "droppass_remote_clock", "unix_seconds")
fn unix_seconds() -> Int

pub type AfkEvent {
  AfkEvent(
    seq: Int,
    org_id: Option(String),
    event_type: String,
    sub: Option(String),
    afk_sid: Option(String),
  )
}

pub type EventOutcome {
  SkippedStale
  Processed(sessions_revoked: Int, vaults_flagged: Int, disconnected_vaults: List(String))
}

pub opaque type SseParser {
  SseParser(buffer: String)
}

pub fn new_sse_parser() -> SseParser {
  SseParser(buffer: "")
}

pub fn read_cursor(storage: Storage) -> Result(#(Int, Option(String)), String) {
  case storage.read_object(cursor_path) {
    Error(port.NotFound) -> Ok(#(0, None))
    Error(_) -> Error("cursor_read_failed")
    Ok(obj) -> {
      use text <- result.try(bit_array.to_string(obj.bytes) |> result.replace_error("invalid_cursor"))
      use seq <- result.map(int.parse(string.trim(text)) |> result.replace_error("invalid_cursor"))
      #(seq, Some(obj.etag))
    }
  }
}

fn advance_cursor(storage: Storage, target_seq: Int, attempts: Int) -> Result(Nil, String) {
  use #(current, etag_opt) <- result.try(read_cursor(storage))
  case target_seq <= current {
    True -> Ok(Nil)
    False -> {
      let body = int.to_string(target_seq) |> bit_array.from_string
      let res = case etag_opt {
        None -> storage.put_if_none_match(cursor_path, body)
        Some(etag) -> storage.put_if_match(cursor_path, etag, body)
      }
      case res {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 -> advance_cursor(storage, target_seq, attempts - 1)
        Error(_) -> Error("cursor_write_failed")
      }
    }
  }
}

fn record_retry_vault(storage: Storage, vault_id: String, sub: String, attempts: Int) -> Result(Nil, String) {
  let entry = vault_id <> ":" <> sub
  case storage.read_object(retry_vaults_path) {
    Error(port.NotFound) -> {
      let body = json.array([entry], json.string) |> json.to_string |> bit_array.from_string
      case storage.put_if_none_match(retry_vaults_path, body) {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 -> record_retry_vault(storage, vault_id, sub, attempts - 1)
        Error(_) -> Error("retry_queue_write_failed")
      }
    }
    Ok(obj) -> {
      use items <- result.try(
        bit_array.to_string(obj.bytes)
        |> result.replace_error("invalid_retry_queue")
        |> result.try(fn(t) { json.parse(t, decode.list(decode.string)) |> result.replace_error("invalid_retry_queue") }),
      )
      case list.contains(items, entry) {
        True -> Ok(Nil)
        False -> {
          let body = json.array([entry, ..items], json.string) |> json.to_string |> bit_array.from_string
          case storage.put_if_match(retry_vaults_path, obj.etag, body) {
            Ok(_) -> Ok(Nil)
            Error(port.PreconditionFailed) if attempts > 1 -> record_retry_vault(storage, vault_id, sub, attempts - 1)
            Error(_) -> Error("retry_queue_write_failed")
          }
        }
      }
    }
    Error(_) -> Error("retry_queue_read_failed")
  }
}

pub fn read_retry_vaults(storage: Storage) -> Result(List(String), String) {
  case storage.read_object(retry_vaults_path) {
    Error(port.NotFound) -> Ok([])
    Error(_) -> Error("retry_queue_read_failed")
    Ok(obj) ->
      bit_array.to_string(obj.bytes)
      |> result.replace_error("invalid_retry_queue")
      |> result.try(fn(t) { json.parse(t, decode.list(decode.string)) |> result.replace_error("invalid_retry_queue") })
  }
}

pub fn parse_event_json(raw: String) -> Result(AfkEvent, String) {
  let payload_dec = {
    use sub <- decode.optional_field("sub", None, decode.optional(decode.string))
    use afk_sid <- decode.optional_field("afk_sid", None, decode.optional(decode.string))
    decode.success(#(sub, afk_sid))
  }
  let decoder = {
    use seq <- decode.field("seq", decode.int)
    use org_id <- decode.optional_field("org_id", None, decode.optional(decode.string))
    use event_type <- decode.field("event_type", decode.string)
    use #(sub, afk_sid) <- decode.optional_field("payload_json", #(None, None), payload_dec)
    decode.success(AfkEvent(seq:, org_id:, event_type:, sub:, afk_sid:))
  }
  json.parse(raw, decoder) |> result.replace_error("invalid_event_json")
}

pub fn feed_sse(parser: SseParser, chunk: String) -> Result(#(List(AfkEvent), SseParser), String) {
  let normalized = string.replace(parser.buffer <> chunk, "\r\n", "\n")
  let parts = string.split(normalized, "\n\n")
  let #(complete, tail) = split_last(parts, [])
  case bit_array.byte_size(bit_array.from_string(tail)) > max_sse_buffer_bytes {
    True -> Error("sse_buffer_overflow")
    False -> {
      use events <- result.map(parse_complete_blocks(complete, []))
      #(events, SseParser(buffer: tail))
    }
  }
}

fn split_last(items: List(String), acc: List(String)) -> #(List(String), String) {
  case items {
    [] -> #([], "")
    [only] -> #(list.reverse(acc), only)
    [head, ..rest] -> split_last(rest, [head, ..acc])
  }
}

fn parse_complete_blocks(blocks: List(String), acc: List(AfkEvent)) -> Result(List(AfkEvent), String) {
  case blocks {
    [] -> Ok(list.reverse(acc))
    [block, ..rest] -> {
      let data_lines =
        string.split(block, "\n")
        |> list.filter_map(fn(line) {
          case line {
            "data: " <> tail -> Ok(tail)
            "data:" <> tail -> Ok(tail)
            _ -> Error(Nil)
          }
        })
      case data_lines {
        [] -> parse_complete_blocks(rest, acc)
        lines -> {
          let payload = string.trim(string.join(lines, "\n"))
          case payload {
            "{}" | "" -> parse_complete_blocks(rest, acc)
            _ -> {
              use evt <- result.try(parse_event_json(payload))
              parse_complete_blocks(rest, [evt, ..acc])
            }
          }
        }
      }
    }
  }
}

pub fn parse_sse_events(chunk: String) -> Result(List(AfkEvent), String) {
  use #(events, _) <- result.map(feed_sse(new_sse_parser(), chunk))
  events
}

pub fn process_event(storage: Storage, event: AfkEvent) -> Result(EventOutcome, String) {
  process_event_at(storage, event, unix_seconds())
}

pub fn process_event_at(storage: Storage, event: AfkEvent, now_unix: Int) -> Result(EventOutcome, String) {
  use #(cursor, _) <- result.try(read_cursor(storage))
  case event.seq <= cursor {
    True -> Ok(SkippedStale)
    False -> {
      use #(revoked, flagged, disconnected) <- result.try(apply_event_effect(storage, event, now_unix))
      use _ <- result.try(advance_cursor(storage, event.seq, max_cursor_retries))
      Ok(Processed(sessions_revoked: revoked, vaults_flagged: flagged, disconnected_vaults: disconnected))
    }
  }
}

fn apply_event_effect(storage: Storage, event: AfkEvent, now_unix: Int) -> Result(#(Int, Int, List(String)), String) {
  case event.event_type, event.org_id, event.sub, event.afk_sid {
    "member.removed", Some(org_id), Some(sub), _ -> {
      let _ = v4_store.remove_org_member(storage, org_id, sub)
      use vaults <- result.try(v4_store.list_org_vaults(storage, org_id) |> result.replace_error("org_index_failed"))
      let #(flagged, disconnected) =
        list.fold(vaults, #(0, []), fn(acc, vault_id) {
          let #(cnt, disc) = acc
          case v4_store.mark_member_removed_for_rekey(storage, vault_id, sub) {
            Ok(True) -> #(cnt + 1, [vault_id, ..disc])
            Ok(False) -> #(cnt, disc)
            Error(_) -> {
              // P2-D: queue failed vault separately so global SSE cursor keeps moving.
              let _ = record_retry_vault(storage, vault_id, sub, max_cursor_retries)
              #(cnt, disc)
            }
          }
        })
      Ok(#(0, flagged, list.reverse(disconnected)))
    }
    "member.enrolled", Some(org_id), Some(sub), _ -> {
      use _ <- result.map(v4_store.add_org_member(storage, org_id, sub) |> result.replace_error("org_member_write_failed"))
      #(0, 0, [])
    }
    "member.updated", Some(org_id), Some(sub), _ -> {
      use _ <- result.map(v4_store.add_org_member(storage, org_id, sub) |> result.replace_error("org_member_write_failed"))
      #(0, 0, [])
    }
    "account.suspended", _, Some(sub), _ -> {
      use _ <- result.try(v4_afk_auth.set_account_status(storage, sub, Suspended) |> result.replace_error("account_status_failed"))
      use count <- result.map(v4_afk_auth.revoke_matching_sessions(storage, sub, fn(_) { True }) |> result.replace_error("session_revoke_failed"))
      #(count, 0, [])
    }
    "account.unsuspended", _, Some(sub), _ -> {
      use _ <- result.map(v4_afk_auth.set_account_status(storage, sub, Active) |> result.replace_error("account_status_failed"))
      #(0, 0, [])
    }
    "account.deleted", _, Some(sub), _ -> {
      use _ <- result.try(v4_afk_auth.set_account_status(storage, sub, Deleted) |> result.replace_error("account_status_failed"))
      use count <- result.map(v4_afk_auth.revoke_matching_sessions(storage, sub, fn(_) { True }) |> result.replace_error("session_revoke_failed"))
      #(count, 0, [])
    }
    "session.revoked", _, Some(sub), sid_opt -> {
      case sid_opt {
        Some(afk_sid) -> {
          use _ <- result.try(v4_afk_auth.mark_sid_revoked(storage, sub, afk_sid) |> result.replace_error("sid_revoke_failed"))
          // P1-F fallback while AFK ID narrow tokens omit `sid`: revoke matching sid
          // AND any session missing `afk_sid` issued at or before event time, plus set
          // `revoked_before` so previously issued sid-less tokens cannot be exchanged.
          use _ <- result.try(v4_afk_auth.mark_revoked_before(storage, sub, now_unix) |> result.replace_error("revoked_before_failed"))
          use count <- result.map(
            v4_afk_auth.revoke_matching_sessions(storage, sub, fn(s) {
              s.afk_sid == Some(afk_sid) || { s.afk_sid == None && s.created_at <= now_unix }
            })
            |> result.replace_error("session_revoke_failed"),
          )
          #(count, 0, [])
        }
        None -> {
          use _ <- result.try(v4_afk_auth.mark_revoked_before(storage, sub, now_unix) |> result.replace_error("revoked_before_failed"))
          use count <- result.map(
            v4_afk_auth.revoke_matching_sessions(storage, sub, fn(s) { s.created_at <= now_unix })
            |> result.replace_error("session_revoke_failed"),
          )
          #(count, 0, [])
        }
      }
    }
    _, _, _, _ -> Ok(#(0, 0, []))
  }
}
