//// Raw authenticated ciphertext transfers. Mist supplies a stream for the
//// request and routes each response chunk after the previous one is sent.

import droppass/sync_blob_store
import droppass/sync_http
import droppass/sync_state
import droppass/sync_store
import gleam/bytes_tree
import gleam/dict
import gleam/erlang/process
import gleam/http.{Get, Head, Put}
import gleam/http/request
import gleam/http/response
import gleam/int
import gleam/option.{None, Some}
import gleam/result
import mist
import open_loop/storage/port.{type Storage}

pub fn handle(
  req: request.Request(mist.Connection), storage: Storage,
  vault: String, item: String, digest: String,
) -> response.Response(mist.ResponseData) {
  case sync_http.valid_id(vault) && sync_http.valid_id(item) && sync_blob_store.valid_digest(digest) {
    False -> error(400, "invalid_blob_id")
    True ->
      case sync_http.authorize_head(req, storage, vault) {
        Error(rejection) -> error(rejection.status, "blob_unavailable")
        Ok(head) ->
          case dict.has_key(head.state.tombstones, item) {
            True -> error(case req.method {
              Put -> 409
              _ -> 410
            }, "tombstoned")
            False -> dispatch(req, storage, vault, head.generation, item, digest)
          }
      }
  }
}

fn dispatch(
  req: request.Request(mist.Connection), storage: Storage,
  vault: String, generation: String, item: String, digest: String,
) -> response.Response(mist.ResponseData) {
  let path = sync_blob_store.object_path(sync_store.object_namespace(vault, generation), item, digest)
  case req.method {
    Head ->
      case storage.stat(path) {
        Ok(_) -> empty(204)
        Error(port.NotFound) -> empty(404)
        Error(_) -> empty(503)
      }
    Put ->
      case request.get_header(req, "content-length") |> result.try(int.parse) {
        Ok(length) if length > 0 ->
          case mist.stream(req) {
            Error(_) -> error(400, "invalid_body")
            Ok(read) ->
              case storage.upload(path, length, digest, translate(read)) {
                Ok(_) | Error(port.PreconditionFailed) -> confirm_upload(storage, vault, generation, item, digest, path)
                Error(port.DigestMismatch) -> error(400, "digest_mismatch")
                Error(port.InvalidBody) -> error(400, "invalid_body")
                Error(_) -> error(503, "storage_unavailable")
              }
          }
        _ -> error(411, "content_length_required")
      }
    Get ->
      case storage.download(path) {
        Ok(stream) -> download(req, stream)
        Error(port.NotFound) -> error(404, "not_found")
        Error(_) -> error(503, "storage_unavailable")
      }
    _ -> error(405, "method_not_allowed")
  }
}

fn translate(
  read: fn(Int) -> Result(mist.Chunk, mist.ReadError),
) -> fn(Int) -> Result(port.BlobInput, Nil) {
  fn(size) {
    case read(size) {
      Ok(mist.Chunk(data, next)) -> Ok(port.BlobChunk(data, translate(next)))
      Ok(mist.Done) -> Ok(port.BlobDone)
      Error(_) -> Error(Nil)
    }
  }
}

fn confirm_upload(storage: Storage, vault: String, generation: String, item: String, digest: String, path: String) -> response.Response(mist.ResponseData) {
  case sync_store.read_head(storage, vault) {
    Ok(#(head, _)) if head.generation == generation ->
      case dict.has_key(head.state.tombstones, item),
        dict.get(head.state.retired_blobs, sync_state.BlobRef(item, digest)) {
        False, Ok(sync_state.Deleting) -> {
          let _ = storage.delete(path)
          error(503, "storage_unavailable")
        }
        False, _ -> empty(204)
        True, _ -> {
          let _ = storage.delete(path)
          error(409, "tombstoned")
        }
      }
    Ok(_) | Error(sync_store.VaultDeleted) | Error(sync_store.Backend(port.NotFound)) -> {
      let _ = storage.delete(path)
      error(410, "vault_deleted")
    }
    Error(_) -> error(503, "storage_unavailable")
  }
}

fn download(req: request.Request(mist.Connection), stream: port.BlobStream) -> response.Response(mist.ResponseData) {
  mist.chunked(
    request: req,
    response: response.new(200)
      |> response.set_header("content-type", "application/octet-stream")
      |> response.set_header("cache-control", "private, no-store"),
    init: fn(subject) {
      process.send(subject, Nil)
      subject
    },
    loop: fn(subject, _, connection) {
      case stream.next() {
        Ok(Some(bytes)) ->
          case mist.send_chunk(connection, bytes) {
            Ok(_) -> {
              process.send(subject, Nil)
              mist.chunk_continue(subject)
            }
            Error(_) -> {
              stream.close()
              mist.chunk_stop_abnormal("blob transfer disconnected")
            }
          }
        Ok(None) -> mist.chunk_stop()
        Error(_) -> {
          stream.close()
          mist.chunk_stop_abnormal("blob storage transfer interrupted")
        }
      }
    },
  )
}

fn new_response(status: Int) {
  case status {
    503 -> response.new(status) |> response.set_header("retry-after", "1")
    _ -> response.new(status)
  }
}

fn empty(status: Int) -> response.Response(mist.ResponseData) {
  new_response(status)
  |> response.set_body(mist.Bytes(bytes_tree.new()))
}

fn error(status: Int, code: String) -> response.Response(mist.ResponseData) {
  new_response(status)
  |> response.set_header("content-type", "application/json")
  |> response.set_body(mist.Bytes(bytes_tree.from_string("{\"error\":\"" <> code <> "\"}")))
}
