//// Two-of-two remote lease halves. Each object holds only a random 32-byte
//// server half, the SHA-256 of the CLI's claim token and an optional Unix
//// deadline. Deleting the object physically erases the half on an
//// unversioned bucket, so the CLI's encrypted copy can no longer be opened.

import droppass/json_http.{type Response, error, reply}
import droppass/sync_http
import droppass/sync_store
import gleam/bit_array
import gleam/crypto
import gleam/dynamic/decode.{type Decoder}
import gleam/http.{Delete, Patch, Post, Put}
import gleam/http/request
import gleam/json
import gleam/option.{type Option, None, Some}
import gleam/result
import mist
import open_loop/storage/port.{type Storage}

// A create body carries two Base64 32-byte values and a deadline.
const lease_max_bytes = 1024

pub type Lease {
  Lease(verifier: BitArray, share: BitArray, expires: Option(Int))
}

pub type ClaimOutcome {
  Granted(share: BitArray, expires: Option(Int))
  Expired
  Unavailable
}

pub fn lease_path(vault: String, generation: String, lease: String) -> String {
  "vaults/"
  <> sync_store.object_namespace(vault, generation)
  <> "/lease/"
  <> lease
}

pub fn encode_lease(lease: Lease) -> BitArray {
  json.object([
    #("v", json.int(1)),
    #("verifier", json.string(bit_array.base64_encode(lease.verifier, True))),
    #("share", json.string(bit_array.base64_encode(lease.share, True))),
    #("expires", json.nullable(lease.expires, json.int)),
  ])
  |> json.to_string
  |> bit_array.from_string
}

fn key_decoder() -> Decoder(BitArray) {
  use value <- decode.then(decode.string)
  case bit_array.base64_decode(value) {
    Ok(bytes) ->
      case bit_array.byte_size(bytes) == 32 {
        True -> decode.success(bytes)
        False -> decode.failure(<<>>, "32-byte value")
      }
    Error(_) -> decode.failure(<<>>, "32-byte value")
  }
}

fn stored_decoder() -> Decoder(Lease) {
  use version <- decode.field("v", decode.int)
  use verifier <- decode.field("verifier", key_decoder())
  use share <- decode.field("share", key_decoder())
  use expires <- decode.field("expires", decode.optional(decode.int))
  case version {
    1 -> decode.success(Lease(verifier, share, expires))
    _ -> decode.failure(Lease(<<>>, <<>>, None), "lease version")
  }
}

pub fn decode_lease(bytes: BitArray) -> Result(Lease, Nil) {
  use text <- result.try(bit_array.to_string(bytes))
  json.parse(text, stored_decoder()) |> result.replace_error(Nil)
}

fn create_decoder() -> Decoder(Lease) {
  use verifier <- decode.field("verifier", key_decoder())
  use share <- decode.field("share", key_decoder())
  use expires <- decode.field("expires", decode.optional(decode.int))
  decode.success(Lease(verifier, share, expires))
}

pub fn live(expires: Option(Int), now: Int) -> Bool {
  case expires {
    Some(deadline) -> now < deadline
    None -> True
  }
}

// The claim token is compared through its digest. A missing, expired or
// mismatched lease gives the same answer apart from expiry.
pub fn claim(lease: Lease, token: BitArray, now: Int) -> ClaimOutcome {
  case live(lease.expires, now) {
    False -> Expired
    True ->
      case
        crypto.secure_compare(crypto.hash(crypto.Sha256, token), lease.verifier)
      {
        True -> Granted(lease.share, lease.expires)
        False -> Unavailable
      }
  }
}

pub fn handle(
  req: request.Request(mist.Connection),
  storage: Storage,
  vault: String,
  lease: String,
  action: Option(String),
) -> Response {
  case sync_http.valid_id(vault) && sync_http.valid_id(lease) {
    False -> error(400, "invalid_lease_id")
    True ->
      case req.method, action {
        Post, Some("claim") -> claim_route(req, storage, vault, lease)
        Put, None ->
          owner(req, storage, vault, fn(generation) {
            create(req, storage, vault, generation, lease)
          })
        Patch, None ->
          owner(req, storage, vault, fn(generation) {
            update(req, storage, lease_path(vault, generation, lease))
          })
        Delete, None ->
          owner(req, storage, vault, fn(generation) {
            erase(storage, lease_path(vault, generation, lease))
          })
        _, _ -> error(404, "not_found")
      }
  }
}

fn owner(
  req: request.Request(mist.Connection),
  storage: Storage,
  vault: String,
  next: fn(String) -> Response,
) -> Response {
  case sync_http.authorize_head(req, storage, vault) {
    Ok(head) -> next(head.generation)
    // Only a missing vault answers 404 here. Name it so clients can tell it
    // from a proxy's 404 and stop retrying.
    Error(rejection) if rejection.status == 404 -> error(404, "vault_not_found")
    Error(rejection) -> rejection
  }
}

fn with_body(
  req: request.Request(mist.Connection),
  decoder: Decoder(a),
  next: fn(a) -> Response,
) -> Response {
  use read <- json_http.with_limited(req, lease_max_bytes, decoder)
  case request.get_header(req, "content-type"), read() {
    Ok("application/json"), Ok(value) -> next(value)
    Ok("application/json"), Error(reason) ->
      json_http.rejection(reason, "invalid_lease")
    _, _ -> error(400, "invalid_lease")
  }
}

fn create(
  req: request.Request(mist.Connection),
  storage: Storage,
  vault: String,
  generation: String,
  lease: String,
) -> Response {
  use value <- with_body(req, create_decoder())
  case live(value.expires, unix_seconds()) {
    False -> error(400, "invalid_lease")
    True -> {
      let path = lease_path(vault, generation, lease)
      case storage.put_if_none_match(path, encode_lease(value)) {
        Error(port.PreconditionFailed) -> error(409, "lease_exists")
        Error(failure) -> sync_http.sync_error(sync_store.Backend(failure))
        // A deletion that listed this generation before the write would
        // otherwise leave the half behind. Recheck and erase it ourselves.
        Ok(_) ->
          case sync_store.read_head(storage, vault) {
            Ok(#(head, _)) if head.generation == generation ->
              reply(201, json.null())
            _ ->
              case storage.delete(path) {
                Ok(_) | Error(port.NotFound) -> error(410, "vault_deleted")
                // The half may remain. The owner retries its erasure.
                Error(failure) ->
                  sync_http.sync_error(sync_store.Backend(failure))
              }
          }
      }
    }
  }
}

fn update(
  req: request.Request(mist.Connection),
  storage: Storage,
  path: String,
) -> Response {
  use expires <- with_body(
    req,
    decode.at(["expires"], decode.optional(decode.int)),
  )
  case storage.read_object(path) {
    Error(port.NotFound) -> error(404, "lease_unavailable")
    Error(failure) -> sync_http.sync_error(sync_store.Backend(failure))
    Ok(object) ->
      case decode_lease(object.bytes), live(expires, unix_seconds()) {
        Error(_), _ -> erase(storage, path)
        Ok(_), False -> erase(storage, path)
        // An expired half is never revived, even before a claim erased it.
        Ok(stored), True ->
          case live(stored.expires, unix_seconds()) {
            False -> expired(storage, path)
            True -> extend(storage, path, object.etag, stored, expires)
          }
      }
  }
}

fn expired(storage: Storage, path: String) -> Response {
  case storage.delete(path) {
    Ok(_) | Error(port.NotFound) -> error(410, "lease_expired")
    Error(failure) -> sync_http.sync_error(sync_store.Backend(failure))
  }
}

fn extend(
  storage: Storage,
  path: String,
  etag: String,
  stored: Lease,
  expires: Option(Int),
) -> Response {
  case storage.put_if_match(path, etag, encode_lease(Lease(..stored, expires:))) {
    Ok(_) ->
      reply(200, json.object([#("expires", json.nullable(expires, json.int))]))
    Error(port.PreconditionFailed) -> error(409, "lease_changed")
    Error(failure) -> sync_http.sync_error(sync_store.Backend(failure))
  }
}

fn erase(storage: Storage, path: String) -> Response {
  case storage.delete(path) {
    Ok(_) | Error(port.NotFound) -> json_http.empty(204)
    Error(failure) -> sync_http.sync_error(sync_store.Backend(failure))
  }
}

fn claim_route(
  req: request.Request(mist.Connection),
  storage: Storage,
  vault: String,
  lease: String,
) -> Response {
  use token <- with_body(req, decode.at(["claim_token"], key_decoder()))
  case sync_store.read_head(storage, vault) {
    Error(sync_store.VaultDeleted) -> error(410, "vault_deleted")
    Error(sync_store.Backend(port.NotFound)) -> error(404, "vault_not_found")
    Error(failure) -> sync_http.sync_error(failure)
    Ok(#(head, _)) -> {
      let path = lease_path(vault, head.generation, lease)
      case storage.read_object(path) {
        Error(port.NotFound) -> error(410, "lease_unavailable")
        Error(failure) -> sync_http.sync_error(sync_store.Backend(failure))
        Ok(object) ->
          case decode_lease(object.bytes) {
            Error(_) -> error(410, "lease_unavailable")
            Ok(stored) ->
              case claim(stored, token, unix_seconds()) {
                // Expiry is enforced here even if no owner is online to delete it.
                Expired -> expired(storage, path)
                Unavailable -> error(410, "lease_unavailable")
                Granted(share, expires) ->
                  reply(
                    200,
                    json.object([
                      #(
                        "share",
                        json.string(bit_array.base64_encode(share, True)),
                      ),
                      #("expires", json.nullable(expires, json.int)),
                    ]),
                  )
              }
          }
      }
    }
  }
}

@external(erlang, "droppass_remote_clock", "unix_seconds")
fn unix_seconds() -> Int
