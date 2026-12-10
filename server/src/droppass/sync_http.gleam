import droppass/sync_blob_store
import droppass/sync_codec.{type VaultHead}
import droppass/sync_state
import droppass/sync_store
import gleam/bit_array
import gleam/crypto
import gleam/dynamic/decode.{type Decoder}
import gleam/http.{Get, Post, Put}
import gleam/http/request
import gleam/int
import gleam/json.{type Json}
import gleam/list
import gleam/option.{None, Some}
import gleam/result
import gleam/string
import open_loop/storage/port.{type Storage}
import wisp

pub fn handle(
  req: wisp.Request,
  storage: Storage,
  publish: fn(String, Int, Bool) -> Nil,
) -> wisp.Response {
  case req.method, wisp.path_segments(req) {
    Get, ["healthz"] -> response(200, json.object([#("ok", json.bool(True))]))
    Put, ["v1", "vaults", vault] if vault != "" ->
      with_vault_id(vault, fn() { create(req, storage, vault) })
    Get, ["v1", "vaults", vault, "bootstrap"] ->
      with_vault_id(vault, fn() {
        case sync_store.read_head(storage, vault) {
          Ok(#(head, _)) ->
            response(
              200,
              json.object([
                #("bootstrap", sync_codec.encode_bytes(head.bootstrap)),
              ]),
            )
          Error(error) -> sync_error(error)
        }
      })
    _, ["v1", "vaults", vault, action] ->
      with_vault_id(vault, fn() {
        case authorize(req, storage, vault) {
          Ok(_) -> authorized(req, storage, vault, action, publish)
          Error(resp) -> resp
        }
      })
    _, _ -> error(404, "not_found")
  }
}

pub fn valid_id(value: String) -> Bool {
  string.length(value) == 32
  && list.all(string.to_graphemes(value), fn(char) {
    string.contains("0123456789abcdef", char)
  })
}

fn with_vault_id(
  vault: String,
  handle: fn() -> wisp.Response,
) -> wisp.Response {
  case valid_id(vault) {
    True -> handle()
    False -> error(400, "invalid_vault_id")
  }
}

fn create(req: wisp.Request, storage: Storage, vault: String) -> wisp.Response {
  case bearer(req) {
    Error(_) -> error(401, "unauthorized")
    Ok(token) ->
      with_body(
        req,
        decode.at(["bootstrap"], sync_codec.bytes_decoder()),
        fn(bootstrap) {
          let verifier = crypto.hash(crypto.Sha256, token)
          case valid_bootstrap(vault, bootstrap) {
            True -> {
              case sync_store.create(storage, vault, bootstrap, verifier) {
                Ok(_) ->
                  response(201, json.object([#("sequence", json.int(0))]))
                Error(sync_store.Backend(port.PreconditionFailed)) ->
                  case sync_store.read_head(storage, vault) {
                    Ok(#(head, _)) if head.bootstrap == bootstrap ->
                      case crypto.secure_compare(verifier, head.verifier) {
                        True ->
                          response(
                            200,
                            json.object([
                              #("sequence", json.int(head.state.sequence)),
                            ]),
                          )
                        False -> error(409, "vault_exists")
                      }
                    _ -> error(409, "vault_exists")
                  }
                Error(error) -> sync_error(error)
              }
            }
            False -> error(400, "invalid_bootstrap")
          }
        },
      )
  }
}

// Deterministic CBOR for [version, id, salt, KDF profile, verifier].
// Profile 3 fixes Argon2id 65536 KiB, 3 passes, 4 lanes, and a 32-byte key.
// The encrypted signing seed has a 12-byte nonce and 32-byte seed plus 16-byte tag.
fn valid_bootstrap(vault: String, bootstrap: BitArray) -> Bool {
  case bootstrap {
    <<
      0x86, 3, 0x78, 32, id:bytes-size(32), 0x50, _:bytes-size(16),
      0x84, 0x1a, 65536:size(32), 3, 4, 0x18, 32,
      0x82, 0x4c, _:bytes-size(12), 0x58, 48, _:bytes-size(48),
      0x59, 8445:size(16), 0x83, 0x59, 2592:size(16), _:bytes-size(2592),
      0x59, 1216:size(16), _:bytes-size(1216), 0x59, 4627:size(16), _:bytes-size(4627)
    >> -> id == bit_array.from_string(vault)
    _ -> False
  }
}

pub fn authorize(
  req: request.Request(body),
  storage: Storage,
  vault: String,
) -> Result(Int, wisp.Response) {
  authorize_head(req, storage, vault) |> result.map(fn(head) { head.state.sequence })
}

pub fn authorize_head(
  req: request.Request(body),
  storage: Storage,
  vault: String,
) -> Result(VaultHead, wisp.Response) {
  use token <- result.try(
    bearer(req) |> result.replace_error(error(401, "unauthorized")),
  )
  authorize_token(storage, vault, token)
}

pub fn authorize_event_bearer(
  storage: Storage,
  vault: String,
  encoded: String,
) -> Result(Nil, Nil) {
  use token <- result.try(decode_bearer(encoded))
  authorize_token(storage, vault, token)
  |> result.map(fn(_) { Nil })
  |> result.replace_error(Nil)
}

fn authorize_token(storage: Storage, vault: String, token: BitArray) -> Result(VaultHead, wisp.Response) {
  use #(head, _) <- result.try(
    sync_store.read_head(storage, vault) |> result.map_error(sync_error),
  )
  case crypto.secure_compare(crypto.hash(crypto.Sha256, token), head.verifier) {
    True -> Ok(head)
    False -> Error(error(401, "unauthorized"))
  }
}

fn bearer(req: request.Request(body)) -> Result(BitArray, Nil) {
  case request.get_header(req, "authorization") {
    Ok("Bearer " <> value) -> decode_bearer(value)
    _ -> Error(Nil)
  }
}

fn decode_bearer(value: String) -> Result(BitArray, Nil) {
  use token <- result.try(bit_array.base64_decode(value))
  case bit_array.byte_size(token) {
    32 -> Ok(token)
    _ -> Error(Nil)
  }
}

fn authorized(
  req: wisp.Request,
  storage: Storage,
  vault: String,
  action: String,
  publish: fn(String, Int, Bool) -> Nil,
) -> wisp.Response {
  case req.method, action {
    Post, "append" ->
      with_body(req, append_decoder(), fn(request) {
        let #(after, operation, mutations) = request
        case valid_id(operation) && list.all(mutations, valid_mutation) {
          False -> error(400, "invalid_operation")
          True ->
            case
              sync_store.append(
                storage,
                vault,
                after,
                operation,
                mutations,
                fn(sequence, due) { publish(vault, sequence, due) },
              )
            {
              Ok(result) -> {
                response(
                  200,
                  json.object([
                    #("sequence", json.int(result.sequence)),
                    #("head", json.int(result.head)),
                  ]),
                )
              }
              Error(error) -> sync_error(error)
            }
        }
      })
    Get, "pull" -> {
      let after =
        list.key_find(wisp.get_query(req), "after") |> result.try(int.parse)
      case after {
        Error(_) -> error(400, "invalid_cursor")
        Ok(after) ->
          case sync_store.pull(storage, vault, after) {
            Error(error) -> sync_error(error)
            Ok(pull) ->
              response(
                200,
                json.object([
                  #("head", json.int(pull.head)),
                  #("through", json.int(pull.through)),
                  #("snapshot", case pull.snapshot {
                    None -> json.null()
                    Some(snapshot) -> sync_codec.snapshot_json(snapshot)
                  }),
                  #(
                    "changes",
                    json.array(pull.changes, sync_codec.candidate_json),
                  ),
                ]),
              )
          }
      }
    }
    Post, "compact" ->
      with_body(req, decode.at(["snapshot"], decode.string), fn(snapshot) {
        case valid_id(snapshot) {
          False -> error(400, "invalid_snapshot_id")
          True ->
            case sync_store.compact(storage, vault, snapshot) {
              Ok(through) ->
                response(200, json.object([#("through", json.int(through))]))
              Error(error) -> sync_error(error)
            }
        }
      })
    _, _ -> error(404, "not_found")
  }
}

fn append_decoder() -> Decoder(#(Int, String, List(sync_state.Mutation))) {
  use after <- decode.field("after", decode.int)
  use operation <- decode.field("operation", decode.string)
  use mutations <- decode.field(
    "mutations",
    decode.list(sync_codec.mutation_decoder()),
  )
  decode.success(#(after, operation, mutations))
}

fn valid_mutation(mutation: sync_state.Mutation) -> Bool {
  case mutation {
    sync_state.Delete(item) -> valid_id(item)
    sync_state.Put(sync_state.Metadata(item), timestamp, sync_state.Inline(ciphertext)) ->
      valid_id(item) && timestamp >= 0 && bit_array.byte_size(ciphertext) > 0
    sync_state.Put(sync_state.Blob(item, field), timestamp, sync_state.BlobObject(digest)) ->
      valid_id(item) && valid_id(field) && timestamp >= 0 && sync_blob_store.valid_digest(digest)
    _ -> False
  }
}

fn with_body(
  req: wisp.Request,
  decoder: Decoder(a),
  next: fn(a) -> wisp.Response,
) -> wisp.Response {
  case wisp.read_body_bits(req) {
    Error(_) -> error(413, "body_too_large")
    Ok(bits) ->
      case bit_array.to_string(bits) {
        Error(_) -> error(400, "invalid_json")
        Ok(raw) ->
          case json.parse(raw, decoder) {
            Ok(value) -> next(value)
            Error(_) -> error(400, "invalid_json")
          }
      }
  }
}

fn sync_error(err: sync_store.SyncError) -> wisp.Response {
  case err {
    sync_store.Backend(port.NotFound) -> error(404, "not_found")
    sync_store.MissingBlob -> error(409, "missing_blob")
    sync_store.Backend(port.PreconditionFailed) ->
      error(409, "head_conflict")
    sync_store.Conflict(sync_state.Tombstoned(_)) -> error(409, "tombstoned")
    sync_store.Conflict(_) | sync_store.ReusedOperation ->
      error(409, "invalid_operation")
    sync_store.InvalidCursor -> error(400, "invalid_cursor")
    sync_store.Backend(_) | sync_store.InvalidObject(_) ->
      error(503, "storage_unavailable")
  }
}

fn error(status: Int, code: String) -> wisp.Response {
  response(status, json.object([#("error", json.string(code))]))
}

fn response(status: Int, body: Json) -> wisp.Response {
  wisp.json_response(json.to_string(body), status)
}
