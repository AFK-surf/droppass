//// Consumer for AFK ID `GET /internal/events/stream` SSE events.
//// - Stateful cross-chunk `SseParser` (never silently drops malformed events).
//// - Monotonic S3 cursor (`v4/afk_events/cursor`) advances ONLY after the event
////   effect succeeds or any failed per-vault rekey flag is durably persisted to
////   `v4/afk_events/retry_vaults` with exponential backoff metadata and the
////   originating `event_seq`.
//// - Per-`(org_id, sub)` org membership records use monotonic `last_event_seq`
////   CAS (with tombstones and `pending_vaults`) so concurrent replicas never
////   regress membership and in-flight joins/creates/re-entries are always seen
////   by concurrent `member.removed` events.
//// - `process_retry_vaults` re-checks current org membership before applying a
////   queued removal and matches exact `(vault_id, sub, event_seq)` on CAS delta
////   merge so stale retries never remove a re-enrolled member or clobber a newer
////   removal task.
//// - Maintains `v4/org_members/<sha256(org_id)>/<sha256(sub)>` on
////   `member.enrolled` / `member.updated` only for `status == "active"` (or
////   omitted `status` on pre-012 legacy rows); `"invited"` is never enrolled.
//// - `session.revoked` revokes matching `afk_sid` AND falls back to revoking sessions
////   without `afk_sid` + setting `revoked_before` cutoff (P1-F).

import droppass/v4_afk_auth.{Active, Deleted, Suspended}
import droppass/v4_store
import gleam/bit_array
import gleam/dict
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

const max_retry_queue_retries = 8

const max_sse_buffer_bytes = 262_144

const retry_backoff_base_seconds = 5

const retry_backoff_max_seconds = 300

const max_abandoned_create_retries = 12

@external(erlang, "droppass_remote_clock", "unix_seconds")
fn unix_seconds() -> Int

pub type AfkEvent {
  AfkEvent(
    seq: Int,
    org_id: Option(String),
    event_type: String,
    sub: Option(String),
    afk_sid: Option(String),
    status: Option(String),
  )
}

pub type RetryVaultEntry {
  RetryVaultEntry(
    vault_id: String,
    org_id: Option(String),
    sub: String,
    event_seq: Int,
    attempts: Int,
    next_retry_at: Int,
  )
}

pub type EventOutcome {
  SkippedStale
  Processed(
    sessions_revoked: Int,
    vaults_flagged: Int,
    disconnected_vaults: List(String),
  )
}

pub opaque type SseParser {
  SseParser(buffer: BitArray)
}

pub fn new_sse_parser() -> SseParser {
  SseParser(buffer: <<>>)
}

pub fn retry_backoff_seconds(attempts: Int) -> Int {
  let clamped = case attempts {
    n if n <= 1 -> 0
    n if n >= 7 -> 6
    n -> n - 1
  }
  let raw = retry_backoff_base_seconds * pow2(clamped)
  case raw > retry_backoff_max_seconds {
    True -> retry_backoff_max_seconds
    False -> raw
  }
}

fn pow2(exp: Int) -> Int {
  case exp <= 0 {
    True -> 1
    False -> 2 * pow2(exp - 1)
  }
}

fn retry_entry_key(vault_id: String, sub: String, event_seq: Int) -> String {
  vault_id <> ":" <> sub <> ":" <> int.to_string(event_seq)
}

fn is_active_enrollment(status: Option(String)) -> Bool {
  case status {
    None | Some("active") -> True
    Some(_) -> False
  }
}

pub fn read_cursor(storage: Storage) -> Result(#(Int, Option(String)), String) {
  case storage.read_object(cursor_path) {
    Error(port.NotFound) -> Ok(#(0, None))
    Error(_) -> Error("cursor_read_failed")
    Ok(obj) -> {
      use text <- result.try(
        bit_array.to_string(obj.bytes) |> result.replace_error("invalid_cursor"),
      )
      use seq <- result.map(
        int.parse(string.trim(text)) |> result.replace_error("invalid_cursor"),
      )
      #(seq, Some(obj.etag))
    }
  }
}

fn advance_cursor(
  storage: Storage,
  target_seq: Int,
  attempts: Int,
) -> Result(Nil, String) {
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
        Error(port.PreconditionFailed) if attempts > 1 ->
          advance_cursor(storage, target_seq, attempts - 1)
        Error(_) -> Error("cursor_write_failed")
      }
    }
  }
}

fn encode_retry_entries(entries: List(RetryVaultEntry)) -> BitArray {
  json.array(entries, fn(e) {
    json.object([
      #("vault_id", json.string(e.vault_id)),
      #("org_id", case e.org_id {
        Some(o) -> json.string(o)
        None -> json.null()
      }),
      #("sub", json.string(e.sub)),
      #("event_seq", json.int(e.event_seq)),
      #("attempts", json.int(e.attempts)),
      #("next_retry_at", json.int(e.next_retry_at)),
    ])
  })
  |> json.to_string
  |> bit_array.from_string
}

fn decode_retry_entries(
  raw: BitArray,
) -> Result(List(RetryVaultEntry), String) {
  use text <- result.try(
    bit_array.to_string(raw) |> result.replace_error("invalid_retry_queue"),
  )
  let entry_dec = {
    use vault_id <- decode.field("vault_id", decode.string)
    use org_id <- decode.optional_field(
      "org_id",
      None,
      decode.optional(decode.string),
    )
    use sub <- decode.field("sub", decode.string)
    use event_seq <- decode.optional_field("event_seq", 0, decode.int)
    use attempts <- decode.optional_field("attempts", 0, decode.int)
    use next_retry_at <- decode.optional_field("next_retry_at", 0, decode.int)
    decode.success(RetryVaultEntry(
      vault_id:,
      org_id:,
      sub:,
      event_seq:,
      attempts:,
      next_retry_at:,
    ))
  }
  case json.parse(text, decode.list(entry_dec)) {
    Ok(entries) -> Ok(entries)
    Error(_) ->
      json.parse(text, decode.list(decode.string))
      |> result.replace_error("invalid_retry_queue")
      |> result.try(fn(legacy) {
        list.try_map(legacy, fn(item) {
          case string.split_once(item, ":") {
            Ok(#(vid, sub)) if vid != "" && sub != "" ->
              Ok(RetryVaultEntry(vid, None, sub, 0, 0, 0))
            _ -> Error("invalid_retry_queue")
          }
        })
      })
  }
}

fn record_retry_vault(
  storage: Storage,
  vault_id: String,
  org_id: Option(String),
  sub: String,
  event_seq: Int,
  now_unix: Int,
  attempts: Int,
) -> Result(Nil, String) {
  let key = retry_entry_key(vault_id, sub, event_seq)
  let fresh =
    RetryVaultEntry(
      vault_id:,
      org_id:,
      sub:,
      event_seq:,
      attempts: 0,
      next_retry_at: now_unix,
    )
  case storage.read_object(retry_vaults_path) {
    Error(port.NotFound) -> {
      let body = encode_retry_entries([fresh])
      case storage.put_if_none_match(retry_vaults_path, body) {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 ->
          record_retry_vault(
            storage,
            vault_id,
            org_id,
            sub,
            event_seq,
            now_unix,
            attempts - 1,
          )
        Error(_) -> Error("retry_queue_write_failed")
      }
    }
    Ok(obj) -> {
      use items <- result.try(decode_retry_entries(obj.bytes))
      case
        list.any(items, fn(e) {
          retry_entry_key(e.vault_id, e.sub, e.event_seq) == key
        })
      {
        True -> Ok(Nil)
        False -> {
          let body = encode_retry_entries([fresh, ..items])
          case storage.put_if_match(retry_vaults_path, obj.etag, body) {
            Ok(_) -> Ok(Nil)
            Error(port.PreconditionFailed) if attempts > 1 ->
              record_retry_vault(
                storage,
                vault_id,
                org_id,
                sub,
                event_seq,
                now_unix,
                attempts - 1,
              )
            Error(_) -> Error("retry_queue_write_failed")
          }
        }
      }
    }
    Error(_) -> Error("retry_queue_read_failed")
  }
}

pub fn read_retry_entries(
  storage: Storage,
) -> Result(List(RetryVaultEntry), String) {
  case storage.read_object(retry_vaults_path) {
    Error(port.NotFound) -> Ok([])
    Error(_) -> Error("retry_queue_read_failed")
    Ok(obj) -> decode_retry_entries(obj.bytes)
  }
}

pub fn read_retry_vaults(storage: Storage) -> Result(List(String), String) {
  use entries <- result.map(read_retry_entries(storage))
  list.map(entries, fn(e) { e.vault_id <> ":" <> e.sub })
}

/// Drains due entries from `retry_vaults`:
/// - Re-checks current org member state before removing so a re-enrolled member
///   is never re-removed by a stale retry.
/// - Applies `fence_or_remove_member_at` guarded by `entry.event_seq`.
/// - Matches exact `(vault_id, sub, event_seq)` on CAS delta merge so a newer
///   removal queued concurrently is never dropped.
/// Returns `#(drained_count, disconnected_pairs)`.
pub fn process_retry_vaults(
  storage: Storage,
  now_unix: Int,
) -> Result(#(Int, List(#(String, String))), String) {
  use entries <- result.try(read_retry_entries(storage))
  let due = list.filter(entries, fn(e) { e.next_retry_at <= now_unix })
  case due {
    [] -> Ok(#(0, []))
    _ -> {
      let #(drained, disconnected, done_keys, bumped) =
        list.fold(due, #(0, [], dict.new(), dict.new()), fn(acc, entry) {
          let #(ok_cnt, disc, done, retry_map) = acc
          let key = retry_entry_key(entry.vault_id, entry.sub, entry.event_seq)
          let bump = fn() {
            let next_attempts = entry.attempts + 1
            let updated =
              RetryVaultEntry(
                ..entry,
                attempts: next_attempts,
                next_retry_at: now_unix + retry_backoff_seconds(next_attempts),
              )
            #(ok_cnt, disc, done, dict.insert(retry_map, key, updated))
          }
          let check_org = case entry.org_id, entry.event_seq > 0 {
            Some(org_id), True ->
              case v4_store.read_org_member(storage, org_id, entry.sub) {
                Ok(Some(state)) -> {
                  let observed =
                    v4_store.pending_intents_for_vault(
                      state.pending_vaults,
                      entry.vault_id,
                    )
                  Ok(#(state.status == "active", observed))
                }
                Ok(None) -> Ok(#(False, []))
                Error(_) -> Error(Nil)
              }
            _, _ -> Ok(#(False, []))
          }
          case check_org {
            Error(_) -> bump()
            Ok(#(True, _)) -> {
              // Member is currently active again; discard stale removal retry.
              #(ok_cnt + 1, disc, dict.insert(done, key, Nil), retry_map)
            }
            Ok(#(False, observed_intents)) -> {
              let in_pending = !list.is_empty(observed_intents)
              case
                v4_store.fence_or_remove_member_at(
                  storage,
                  entry.vault_id,
                  entry.sub,
                  entry.event_seq,
                  in_pending,
                )
              {
                Ok(#(True, _)) -> {
                  case entry.org_id, in_pending {
                    Some(org_id), True -> {
                      let _ =
                        v4_store.finish_org_join_intents(
                          storage,
                          org_id,
                          entry.sub,
                          observed_intents,
                        )
                      Nil
                    }
                    _, _ -> Nil
                  }
                  #(
                    ok_cnt + 1,
                    [#(entry.vault_id, entry.sub), ..disc],
                    dict.insert(done, key, Nil),
                    retry_map,
                  )
                }
                Ok(#(False, True)) -> {
                  case entry.org_id, in_pending {
                    Some(org_id), True -> {
                      let _ =
                        v4_store.finish_org_join_intents(
                          storage,
                          org_id,
                          entry.sub,
                          observed_intents,
                        )
                      Nil
                    }
                    _, _ -> Nil
                  }
                  #(ok_cnt + 1, disc, dict.insert(done, key, Nil), retry_map)
                }
                Ok(#(False, False)) ->
                  // Head not created yet; if still in pending_vaults, retry until
                  // bounded abandoned-create attempts expire, then clear only observed intents.
                  case
                    in_pending
                    && entry.attempts + 1 < max_abandoned_create_retries
                  {
                    True -> bump()
                    False -> {
                      case entry.org_id, in_pending {
                        Some(org_id), True -> {
                          let _ =
                            v4_store.finish_org_join_intents(
                              storage,
                              org_id,
                              entry.sub,
                              observed_intents,
                            )
                          Nil
                        }
                        _, _ -> Nil
                      }
                      #(
                        ok_cnt + 1,
                        disc,
                        dict.insert(done, key, Nil),
                        retry_map,
                      )
                    }
                  }
                Error(_) -> bump()
              }
            }
          }
        })
      use _ <- result.map(apply_retry_delta(
        storage,
        done_keys,
        bumped,
        max_retry_queue_retries,
      ))
      #(drained, list.reverse(disconnected))
    }
  }
}

fn apply_retry_delta(
  storage: Storage,
  done_keys: dict.Dict(String, Nil),
  bumped: dict.Dict(String, RetryVaultEntry),
  attempts: Int,
) -> Result(Nil, String) {
  case storage.read_object(retry_vaults_path) {
    Error(port.NotFound) -> Ok(Nil)
    Error(_) -> Error("retry_queue_read_failed")
    Ok(obj) -> {
      use current <- result.try(decode_retry_entries(obj.bytes))
      let next =
        list.filter_map(current, fn(entry) {
          let key = retry_entry_key(entry.vault_id, entry.sub, entry.event_seq)
          case dict.has_key(done_keys, key) {
            True -> Error(Nil)
            False ->
              case dict.get(bumped, key) {
                Ok(updated) if updated.attempts > entry.attempts -> Ok(updated)
                _ -> Ok(entry)
              }
          }
        })
      case
        storage.put_if_match(
          retry_vaults_path,
          obj.etag,
          encode_retry_entries(next),
        )
      {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 ->
          apply_retry_delta(storage, done_keys, bumped, attempts - 1)
        Error(_) -> Error("retry_queue_write_failed")
      }
    }
  }
}

pub fn parse_event_json(raw: String) -> Result(AfkEvent, String) {
  let payload_dec = {
    use sub <- decode.optional_field(
      "sub",
      None,
      decode.optional(decode.string),
    )
    use afk_sid <- decode.optional_field(
      "afk_sid",
      None,
      decode.optional(decode.string),
    )
    use status <- decode.optional_field(
      "status",
      None,
      decode.optional(decode.string),
    )
    decode.success(#(sub, afk_sid, status))
  }
  let decoder = {
    use seq <- decode.field("seq", decode.int)
    use org_id <- decode.optional_field(
      "org_id",
      None,
      decode.optional(decode.string),
    )
    use event_type <- decode.field("event_type", decode.string)
    use #(sub, afk_sid, status) <- decode.optional_field(
      "payload_json",
      #(None, None, None),
      payload_dec,
    )
    decode.success(AfkEvent(seq:, org_id:, event_type:, sub:, afk_sid:, status:))
  }
  json.parse(raw, decoder) |> result.replace_error("invalid_event_json")
}

pub fn feed_sse_bytes(
  parser: SseParser,
  chunk: BitArray,
) -> Result(#(List(AfkEvent), SseParser), String) {
  let combined = normalize_crlf(bit_array.append(parser.buffer, chunk), <<>>)
  let #(complete, tail) = split_sse_blocks(combined, <<>>, [])
  case bit_array.byte_size(tail) > max_sse_buffer_bytes {
    True -> Error("sse_buffer_overflow")
    False -> {
      use events <- result.map(parse_complete_block_bytes(complete, []))
      #(events, SseParser(buffer: tail))
    }
  }
}

pub fn feed_sse(
  parser: SseParser,
  chunk: String,
) -> Result(#(List(AfkEvent), SseParser), String) {
  feed_sse_bytes(parser, bit_array.from_string(chunk))
}

fn normalize_crlf(input: BitArray, acc: BitArray) -> BitArray {
  case input {
    <<>> -> acc
    <<13, 10, rest:bytes>> -> normalize_crlf(rest, <<acc:bits, 10>>)
    <<byte:8, rest:bytes>> -> normalize_crlf(rest, <<acc:bits, byte>>)
    _ -> bit_array.append(acc, input)
  }
}

fn split_sse_blocks(
  input: BitArray,
  cur: BitArray,
  acc: List(BitArray),
) -> #(List(BitArray), BitArray) {
  case input {
    <<>> -> #(list.reverse(acc), cur)
    <<10, 10, rest:bytes>> -> split_sse_blocks(rest, <<>>, [cur, ..acc])
    <<byte:8, rest:bytes>> -> split_sse_blocks(rest, <<cur:bits, byte>>, acc)
    _ -> #(list.reverse(acc), bit_array.append(cur, input))
  }
}

fn parse_complete_block_bytes(
  blocks: List(BitArray),
  acc: List(AfkEvent),
) -> Result(List(AfkEvent), String) {
  case blocks {
    [] -> Ok(list.reverse(acc))
    [block_bytes, ..rest] -> {
      use block <- result.try(
        bit_array.to_string(block_bytes)
        |> result.replace_error("invalid_event_utf8"),
      )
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
        [] -> parse_complete_block_bytes(rest, acc)
        lines -> {
          let payload = string.trim(string.join(lines, "\n"))
          case payload {
            "{}" | "" -> parse_complete_block_bytes(rest, acc)
            _ -> {
              use evt <- result.try(parse_event_json(payload))
              parse_complete_block_bytes(rest, [evt, ..acc])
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

pub fn process_event(
  storage: Storage,
  event: AfkEvent,
) -> Result(EventOutcome, String) {
  process_event_at(storage, event, unix_seconds())
}

pub fn process_event_at(
  storage: Storage,
  event: AfkEvent,
  now_unix: Int,
) -> Result(EventOutcome, String) {
  use #(cursor, _) <- result.try(read_cursor(storage))
  case event.seq <= cursor {
    True -> Ok(SkippedStale)
    False -> {
      use #(revoked, flagged, disconnected) <- result.try(apply_event_effect(
        storage,
        event,
        now_unix,
      ))
      use _ <- result.try(advance_cursor(storage, event.seq, max_cursor_retries))
      Ok(Processed(
        sessions_revoked: revoked,
        vaults_flagged: flagged,
        disconnected_vaults: disconnected,
      ))
    }
  }
}

fn unique_concat(a: List(String), b: List(String)) -> List(String) {
  list.fold(b, a, fn(acc, x) {
    case list.contains(acc, x) {
      True -> acc
      False -> [x, ..acc]
    }
  })
}

fn apply_org_removal(
  storage: Storage,
  org_id: String,
  sub: String,
  event_seq: Int,
  now_unix: Int,
) -> Result(#(Int, Int, List(String)), String) {
  use #(_applied, latest_state) <- result.try(
    v4_store.apply_org_member_event(storage, org_id, sub, "removed", event_seq)
    |> result.replace_error("org_member_remove_failed"),
  )
  // Ignore lagging replica removals that were superseded by a newer event_seq
  // (e.g., member re-enrolled or new AutoJoin in flight).
  case
    event_seq < latest_state.last_event_seq || latest_state.status != "removed"
  {
    True -> Ok(#(0, 0, []))
    False -> {
      let pending_entries = latest_state.pending_vaults
      let pending_vids =
        list.map(pending_entries, v4_store.pending_intent_vault_id)
      use org_vaults <- result.try(
        v4_store.list_org_vaults(storage, org_id)
        |> result.replace_error("org_index_failed"),
      )
      let vaults = unique_concat(org_vaults, pending_vids)
      use #(flagged, disconnected) <- result.map(
        list.try_fold(vaults, #(0, []), fn(acc, vault_id) {
          let #(cnt, disc) = acc
          let observed_intents =
            v4_store.pending_intents_for_vault(pending_entries, vault_id)
          let in_pending = !list.is_empty(observed_intents)
          case
            v4_store.fence_or_remove_member_at(
              storage,
              vault_id,
              sub,
              event_seq,
              in_pending,
            )
          {
            Ok(#(True, _)) -> {
              case in_pending {
                True -> {
                  let _ =
                    v4_store.finish_org_join_intents(
                      storage,
                      org_id,
                      sub,
                      observed_intents,
                    )
                  Nil
                }
                False -> Nil
              }
              Ok(#(cnt + 1, [vault_id, ..disc]))
            }
            Ok(#(False, True)) -> {
              case in_pending {
                True -> {
                  let _ =
                    v4_store.finish_org_join_intents(
                      storage,
                      org_id,
                      sub,
                      observed_intents,
                    )
                  Nil
                }
                False -> Nil
              }
              Ok(#(cnt, disc))
            }
            Ok(#(False, False)) ->
              case in_pending {
                False -> Ok(#(cnt, disc))
                True -> {
                  // Vault create registered pending_vaults but hasn't published head yet;
                  // enqueue retry bound to event_seq so even a post-head crash is reconciled.
                  use _ <- result.map(record_retry_vault(
                    storage,
                    vault_id,
                    Some(org_id),
                    sub,
                    event_seq,
                    now_unix,
                    max_cursor_retries,
                  ))
                  #(cnt, disc)
                }
              }
            Error(_) -> {
              // Persist failed vault for backoff retry BEFORE advancing cursor;
              // fail closed if even persisting the retry record fails.
              use _ <- result.map(record_retry_vault(
                storage,
                vault_id,
                Some(org_id),
                sub,
                event_seq,
                now_unix,
                max_cursor_retries,
              ))
              #(cnt, disc)
            }
          }
        }),
      )
      #(0, flagged, list.reverse(disconnected))
    }
  }
}

fn apply_event_effect(
  storage: Storage,
  event: AfkEvent,
  now_unix: Int,
) -> Result(#(Int, Int, List(String)), String) {
  case event.event_type, event.org_id, event.sub, event.afk_sid {
    "member.removed", Some(org_id), Some(sub), _ ->
      apply_org_removal(storage, org_id, sub, event.seq, now_unix)
    "member.enrolled", Some(org_id), Some(sub), _ -> {
      let status = case is_active_enrollment(event.status) {
        True -> "active"
        False -> "invited"
      }
      use _ <- result.map(
        v4_store.apply_org_member_event(storage, org_id, sub, status, event.seq)
        |> result.replace_error("org_member_write_failed"),
      )
      #(0, 0, [])
    }
    "member.updated", Some(org_id), Some(sub), _ -> {
      let status = case is_active_enrollment(event.status) {
        True -> "active"
        False ->
          case event.status {
            Some("invited") -> "invited"
            _ -> "removed"
          }
      }
      case status {
        "removed" ->
          apply_org_removal(storage, org_id, sub, event.seq, now_unix)
        _ -> {
          use _ <- result.map(
            v4_store.apply_org_member_event(
              storage,
              org_id,
              sub,
              status,
              event.seq,
            )
            |> result.replace_error("org_member_write_failed"),
          )
          #(0, 0, [])
        }
      }
    }
    "account.suspended", _, Some(sub), _ -> {
      use applied <- result.try(
        v4_afk_auth.set_account_status_at(storage, sub, Suspended, event.seq)
        |> result.replace_error("account_status_failed"),
      )
      case applied {
        False -> Ok(#(0, 0, []))
        True -> {
          use count <- result.map(
            v4_afk_auth.revoke_matching_sessions(storage, sub, fn(_) { True })
            |> result.replace_error("session_revoke_failed"),
          )
          #(count, 0, [])
        }
      }
    }
    "account.unsuspended", _, Some(sub), _ -> {
      use _ <- result.map(
        v4_afk_auth.set_account_status_at(storage, sub, Active, event.seq)
        |> result.replace_error("account_status_failed"),
      )
      #(0, 0, [])
    }
    "account.deleted", _, Some(sub), _ -> {
      use applied <- result.try(
        v4_afk_auth.set_account_status_at(storage, sub, Deleted, event.seq)
        |> result.replace_error("account_status_failed"),
      )
      case applied {
        False -> Ok(#(0, 0, []))
        True -> {
          use count <- result.map(
            v4_afk_auth.revoke_matching_sessions(storage, sub, fn(_) { True })
            |> result.replace_error("session_revoke_failed"),
          )
          #(count, 0, [])
        }
      }
    }
    "session.revoked", _, Some(sub), sid_opt -> {
      case sid_opt {
        Some(afk_sid) -> {
          use _ <- result.try(
            v4_afk_auth.mark_sid_revoked(storage, sub, afk_sid)
            |> result.replace_error("sid_revoke_failed"),
          )
          use _ <- result.try(
            v4_afk_auth.mark_revoked_before(storage, sub, now_unix)
            |> result.replace_error("revoked_before_failed"),
          )
          use count <- result.map(
            v4_afk_auth.revoke_matching_sessions(storage, sub, fn(s) {
              s.afk_sid == Some(afk_sid)
              || { s.afk_sid == None && s.created_at <= now_unix }
            })
            |> result.replace_error("session_revoke_failed"),
          )
          #(count, 0, [])
        }
        None -> {
          use _ <- result.try(
            v4_afk_auth.mark_revoked_before(storage, sub, now_unix)
            |> result.replace_error("revoked_before_failed"),
          )
          use count <- result.map(
            v4_afk_auth.revoke_matching_sessions(storage, sub, fn(s) {
              s.created_at <= now_unix
            })
            |> result.replace_error("session_revoke_failed"),
          )
          #(count, 0, [])
        }
      }
    }
    _, _, _, _ -> Ok(#(0, 0, []))
  }
}
