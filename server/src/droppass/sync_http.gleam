import droppass/bootstrap
import droppass/json_http.{type Response, error, reply}
import droppass/sync_blob_store
import droppass/sync_codec.{type VaultHead}
import droppass/sync_compaction
import droppass/sync_state
import droppass/sync_store
import gleam/bit_array
import gleam/crypto
import gleam/dynamic/decode.{type Decoder}
import gleam/http.{Delete, Get, Post, Put}
import gleam/http/request
import gleam/http/response
import gleam/int
import gleam/json
import gleam/list
import gleam/option.{None, Some}
import gleam/result
import gleam/string
import open_loop/storage/port.{type Storage}
import mist

const bootstrap_max_bytes = 16_384

pub fn handle(
  req: request.Request(mist.Connection),
  storage: Storage,
  grace: Int,
  publish: fn(String, String, Int, Bool) -> Nil,
  disconnect: fn(String, String) -> Nil,
) -> Response {
  case req.method, request.path_segments(req) {
    Get, ["healthz"] -> reply(200, json.object([#("ok", json.bool(True))]))
    Put, ["v1", "vaults", vault] if vault != "" ->
      with_vault_id(vault, fn() { create(req, storage, vault) })
    Delete, ["v1", "vaults", vault] ->
      with_vault_id(vault, fn() {
        case bearer(req) {
          Error(_) -> error(401, "unauthorized")
          Ok(token) ->
            case sync_store.delete_vault(
              storage, vault, crypto.hash(crypto.Sha256, token), disconnect(vault, _),
            ) {
              Ok(_) -> json_http.empty(204)
              Error(failure) -> sync_error(failure)
            }
        }
      })
    Get, ["v1", "vaults", vault, "bootstrap"] ->
      with_vault_id(vault, fn() {
        case request.get_header(req, "authorization") {
          Ok(_) ->
            case authorize_head(req, storage, vault) {
              Ok(head) ->
                reply(
                  200,
                  json.object([
                    #("bootstrap", sync_codec.encode_bytes(head.bootstrap)),
                  ]),
                )
              Error(resp) -> resp
            }
          Error(_) ->
            case sync_store.read_head(storage, vault) {
              Ok(#(head, _)) ->
                case bootstrap.public(vault, head.bootstrap) {
                  Ok(public_bytes) ->
                    reply(
                      200,
                      json.object([
                        #("bootstrap", sync_codec.encode_bytes(public_bytes)),
                      ]),
                    )
                  Error(_) -> error(503, "storage_unavailable")
                }
              Error(error) -> sync_error(error)
            }
        }
      })
    _, ["v1", "vaults", vault, action] ->
      with_vault_id(vault, fn() {
        case authorize_head(req, storage, vault) {
          Ok(head) -> authorized(req, storage, vault, head, grace, action, publish)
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
  handle: fn() -> Response,
) -> Response {
  case valid_id(vault) {
    True -> handle()
    False -> error(400, "invalid_vault_id")
  }
}

fn create(req: request.Request(mist.Connection), storage: Storage, vault: String) -> Response {
  use read <- json_http.with_limited(req, bootstrap_max_bytes, decode.at(["bootstrap"], sync_codec.bytes_decoder()))
  case bearer(req) {
    Error(_) -> error(401, "unauthorized")
    Ok(token) ->
      case read() {
        Error(reason) -> json_http.rejection(reason, "invalid_json")
        Ok(bootstrap) -> {
          let verifier = crypto.hash(crypto.Sha256, token)
          case bootstrap.valid(vault, bootstrap) {
            True -> {
              case sync_store.create(storage, vault, bootstrap, verifier) {
                Ok(_) ->
                  reply(201, json.object([#("sequence", json.int(0))]))
                Error(sync_store.Backend(port.PreconditionFailed)) ->
                  case sync_store.read_head(storage, vault) {
                    Ok(#(head, _)) if head.bootstrap == bootstrap ->
                      case crypto.secure_compare(verifier, head.verifier) {
                        True ->
                          reply(
                            200,
                            json.object([
                              #("sequence", json.int(head.state.sequence)),
                            ]),
                          )
                        False -> error(409, "vault_exists")
                      }
                    Error(sync_store.VaultDeleted) -> error(410, "vault_deleted")
                    _ -> error(409, "vault_exists")
                  }
                Error(error) -> sync_error(error)
              }
            }
            False -> error(400, "invalid_bootstrap")
          }
        }
      }
  }
}

pub fn authorize(
  req: request.Request(body),
  storage: Storage,
  vault: String,
) -> Result(Int, Response) {
  authorize_head(req, storage, vault) |> result.map(fn(head) { head.state.sequence })
}

pub fn authorize_head(
  req: request.Request(body),
  storage: Storage,
  vault: String,
) -> Result(VaultHead, Response) {
  use token <- result.try(
    bearer(req) |> result.replace_error(error(401, "unauthorized")),
  )
  authorize_token(storage, vault, token)
}

pub fn authorize_event_bearer(
  storage: Storage,
  vault: String,
  encoded: String,
) -> Result(VaultHead, Nil) {
  use token <- result.try(decode_bearer(encoded))
  authorize_token(storage, vault, token)
  |> result.replace_error(Nil)
}

fn authorize_token(storage: Storage, vault: String, token: BitArray) -> Result(VaultHead, Response) {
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
  req: request.Request(mist.Connection),
  storage: Storage,
  vault: String,
  head: VaultHead,
  grace: Int,
  action: String,
  publish: fn(String, String, Int, Bool) -> Nil,
) -> Response {
  let generation = head.generation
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
                generation,
                after,
                operation,
                mutations,
                fn(sequence, due) { publish(vault, generation, sequence, due) },
              )
            {
              Ok(result) -> {
                reply(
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
      case sync_state.has_due_reclaim(head.state, sync_store.unix_seconds()) {
        True -> sync_compaction.request(storage, vault, grace)
        False -> Nil
      }
      let after =
        list.key_find(result.unwrap(request.get_query(req), []), "after") |> result.try(int.parse)
      case after {
        Error(_) -> error(400, "invalid_cursor")
        Ok(after) ->
          case sync_store.pull(storage, vault, generation, after) {
            Error(error) -> sync_error(error)
            Ok(pull) ->
              reply(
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
            case sync_store.compact(storage, vault, generation, snapshot, grace) {
              Ok(#(through, delay)) -> {
                sync_compaction.wake_after(storage, vault, grace, delay)
                reply(200, json.object([#("through", json.int(through))]))
              }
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
  req: request.Request(mist.Connection),
  decoder: Decoder(a),
  next: fn(a) -> Response,
) -> Response {
  case json_http.read(req, decoder) {
    Ok(value) -> next(value)
    Error(_) -> error(400, "invalid_json")
  }
}

pub fn sync_error(err: sync_store.SyncError) -> Response {
  case err {
    sync_store.VaultDeleted -> error(410, "vault_deleted")
    sync_store.Unauthorized -> error(401, "unauthorized")
    sync_store.Backend(port.NotFound) -> error(404, "not_found")
    sync_store.MissingBlob -> error(409, "missing_blob")
    sync_store.Backend(port.PreconditionFailed) ->
      error(409, "head_conflict")
    sync_store.Conflict(sync_state.Tombstoned(_)) -> error(409, "tombstoned")
    sync_store.Conflict(_) | sync_store.ReusedOperation ->
      error(409, "invalid_operation")
    sync_store.InvalidCursor -> error(400, "invalid_cursor")
    sync_store.Backend(port.OutcomeUnknown(_)) -> error(504, "outcome_unknown")
    sync_store.Backend(_) | sync_store.InvalidObject(_) ->
      error(503, "storage_unavailable") |> response.set_header("retry-after", "1")
  }
}
