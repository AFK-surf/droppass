//// The S3 prefix is the index. Use an unversioned bucket so DELETE erases the share.

import droppass/json_http.{empty, error, reply}
import droppass/v4_afk_auth as auth
import gleam/bit_array
import gleam/crypto
import gleam/dynamic/decode
import gleam/http.{Delete, Get, Patch, Post, Put}
import gleam/http/response
import gleam/json
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import open_loop/storage/port.{type Storage}

type Lease {
  Lease(
    verifier: BitArray,
    share: BitArray,
    expires: Option(Int),
    label: String,
    creator: String,
    created: Int,
  )
}

fn secret(s) {
  use bytes <- result.try(auth.b64url_decode(s))
  case bit_array.byte_size(bytes) == 32 && auth.b64url_encode(bytes) == s {
    True -> Ok(bytes)
    False -> Error(Nil)
  }
}

fn parse(raw, decoder) {
  use _ <- result.try(auth.json_decode_strict(raw) |> result.replace_error(Nil))
  json.parse_bits(raw, decoder) |> result.replace_error(Nil)
}

fn expiry() {
  use e <- decode.field("expires", decode.optional(decode.int))
  decode.success(e)
}

fn lease(raw, actor) {
  let decoder = {
    use v <- decode.field("verifier", decode.string)
    use s <- decode.field("share", decode.string)
    use l <- decode.optional_field("label", "", decode.string)
    use e <- decode.field("expires", decode.optional(decode.int))
    case actor {
      Some(#(sub, now)) -> decode.success(#(v, s, l, e, sub, now))
      None -> {
        use sub <- decode.field("created_by", decode.string)
        use now <- decode.field("created_at", decode.int)
        decode.success(#(v, s, l, e, sub, now))
      }
    }
  }
  use #(v, s, l, e, sub, now) <- result.try(parse(raw, decoder))
  use verifier <- result.try(secret(v))
  use share <- result.try(secret(s))
  case bit_array.byte_size(bit_array.from_string(l)) <= 256 {
    True -> Ok(Lease(verifier, share, e, l, sub, now))
    False -> Error(Nil)
  }
}

fn fields(id, l: Lease) {
  [
    #("lease_id", json.string(id)),
    #("expires", json.nullable(l.expires, json.int)),
    #("label", json.string(l.label)),
    #("created_by", json.string(l.creator)),
    #("created_at", json.int(l.created)),
  ]
}

fn encode(id, l: Lease) {
  json.object([
    #("verifier", json.string(auth.b64url_encode(l.verifier))),
    #("share", json.string(auth.b64url_encode(l.share))),
    ..fields(id, l)
  ])
  |> json.to_string
  |> bit_array.from_string
}

fn expired(e, now) {
  case e {
    Some(t) -> t <= now
    None -> False
  }
}

fn failure(reason) {
  case reason {
    port.OutcomeUnknown(_) -> error(504, "outcome_unknown")
    _ ->
      error(503, "storage_unavailable")
      |> response.set_header("retry-after", "1")
  }
}

fn erase(storage: Storage, path, res) {
  case storage.delete(path) {
    Ok(_) -> res
    Error(reason) -> failure(reason)
  }
}

fn listing(storage: Storage, dir, clock) {
  let rows = {
    use entries <- result.try(storage.list(dir))
    list.try_fold(entries, [], fn(acc, entry) {
      let id =
        entry.path
        |> string.drop_start(string.length(dir) + 1)
        |> string.drop_end(5)
      case
        !entry.is_dir
        && auth.valid_hex(id, 32)
        && entry.path == dir <> "/" <> id <> ".json"
      {
        False -> Ok(acc)
        True ->
          case storage.read_object(entry.path) {
            Error(port.NotFound) -> Ok(acc)
            Error(e) -> Error(e)
            Ok(obj) -> {
              use l <- result.map(
                lease(obj.bytes, None) |> result.replace_error(port.InvalidBody),
              )
              case expired(l.expires, clock()) {
                True -> {
                  let _ = storage.delete(entry.path)
                  acc
                }
                False -> [json.object(fields(id, l)), ..acc]
              }
            }
          }
      }
    })
  }
  case rows {
    Ok(items) ->
      reply(200, json.object([#("leases", json.array(items, fn(x) { x }))]))
      |> response.set_header("cache-control", "no-store")
    Error(reason) -> failure(reason)
  }
}

fn existing(storage: Storage, path, clock, missing, authorized, then) {
  case storage.read_object(path) {
    Error(port.NotFound) -> missing
    Error(reason) -> failure(reason)
    Ok(obj) ->
      case lease(obj.bytes, None) {
        Error(_) -> failure(port.InvalidBody)
        Ok(l) ->
          case authorized(l) {
            False -> missing
            True -> {
              let now = clock()
              case expired(l.expires, now) {
                True -> erase(storage, path, error(410, "lease_expired"))
                False -> then(l, obj.etag, now)
              }
            }
          }
      }
  }
}

pub fn handle(
  storage: Storage,
  vault: String,
  method: http.Method,
  parts: List(String),
  actor: Option(String),
  raw: BitArray,
  clock: fn() -> Int,
) -> json_http.Response {
  let dir = "v4/vaults/" <> vault <> "/leases"
  let id = list.first(parts) |> result.unwrap("")
  let path = dir <> "/" <> id <> ".json"
  case auth.valid_hex(vault, 32) && { parts == [] || auth.valid_hex(id, 32) } {
    False -> error(400, "invalid_lease")
    True ->
      case method, parts, actor {
        Get, [], Some(_) -> listing(storage, dir, clock)
        Put, [_], Some(sub) -> {
          let now = clock()
          case lease(raw, Some(#(sub, now))) {
            Error(_) -> error(400, "invalid_lease")
            Ok(l) ->
              case expired(l.expires, now) {
                True -> error(400, "invalid_lease")
                False ->
                  case storage.put_if_none_match(path, encode(id, l)) {
                    Ok(_) -> reply(201, json.object(fields(id, l)))
                    Error(port.PreconditionFailed) -> error(409, "lease_exists")
                    Error(reason) -> failure(reason)
                  }
              }
          }
        }
        Delete, [_], Some(_) -> erase(storage, path, empty(204))
        Patch, [_], Some(_) -> {
          case parse(raw, expiry()) {
            Error(_) -> error(400, "invalid_lease")
            Ok(e) -> {
              use l, etag, now <- existing(
                storage,
                path,
                clock,
                error(404, "not_found"),
                fn(_) { True },
              )
              case expired(e, now) {
                True -> erase(storage, path, empty(204))
                False -> {
                  let next = Lease(..l, expires: e)
                  case storage.put_if_match(path, etag, encode(id, next)) {
                    Ok(_) -> reply(200, json.object(fields(id, next)))
                    Error(port.PreconditionFailed) ->
                      error(409, "lease_conflict")
                    Error(port.NotFound) -> error(404, "not_found")
                    Error(reason) -> failure(reason)
                  }
                }
              }
            }
          }
        }
        Post, [_, "claim"], None -> {
          let decoder = {
            use t <- decode.field("claim_token", decode.string)
            decode.success(t)
          }
          case parse(raw, decoder) |> result.try(secret) {
            Error(_) -> error(400, "invalid_claim_token")
            Ok(token) -> {
              let missing = error(410, "lease_unavailable")
              use l, _, _ <- existing(storage, path, clock, missing, fn(l) {
                auth.ct_equal(crypto.hash(crypto.Sha256, token), l.verifier)
              })
              reply(
                200,
                json.object([
                  #("share", json.string(auth.b64url_encode(l.share))),
                  #("expires", json.nullable(l.expires, json.int)),
                ]),
              )
              |> response.set_header("cache-control", "no-store")
            }
          }
        }
        _, _, _ -> error(404, "not_found")
      }
  }
}
