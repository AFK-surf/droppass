//// JSON endpoints share Mist's framed stream. The read size is a working
//// buffer, independent of the length of the JSON document being decoded.

import gleam/bit_array
import gleam/bytes_tree
import gleam/dynamic/decode.{type Decoder}
import gleam/http/request.{type Request}
import gleam/http/response
import gleam/int
import gleam/json
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import mist

pub type Response =
  response.Response(mist.ResponseData)

pub fn empty(status: Int) -> Response {
  response.new(status) |> response.set_body(mist.Bytes(bytes_tree.new()))
}

const read_chunk_bytes = 16_384

pub type ReadError {
  InvalidJson
  TooLarge
  LengthRequired
}

pub fn rejection(reason: ReadError, invalid: String) -> Response {
  case reason {
    InvalidJson -> error(400, invalid)
    TooLarge ->
      error(413, "payload_too_large")
      |> response.set_header("connection", "close")
    LengthRequired ->
      error(411, "content_length_required")
      |> response.set_header("connection", "close")
  }
}

// Mist buffers a complete transfer chunk before yielding any of it.
pub fn check_length(
  req: Request(body),
  max_bytes: Int,
) -> Result(Nil, ReadError) {
  case request.get_header(req, "transfer-encoding") {
    Ok(_) -> Error(TooLarge)
    Error(_) ->
      case list.filter(req.headers, fn(h) { h.0 == "content-length" }) {
        [#(_, value)] ->
          case value {
            "+" <> _ | "-" <> _ -> Error(LengthRequired)
            _ ->
              case int.parse(value) {
                Ok(n) if n > max_bytes -> Error(TooLarge)
                Ok(n) if n >= 0 -> Ok(Nil)
                _ -> Error(LengthRequired)
              }
          }
        _ -> Error(LengthRequired)
      }
  }
}

pub fn read(
  req: Request(mist.Connection),
  decoder: Decoder(a),
) -> Result(a, ReadError) {
  read_body(req, None, decoder)
}

// Check framing before authorization, then let the handler defer reading
// and decoding until after its own header checks.
pub fn with_limited(
  req: Request(mist.Connection),
  max_bytes: Int,
  decoder: Decoder(a),
  next: fn(fn() -> Result(a, ReadError)) -> Response,
) -> Response {
  case check_length(req, max_bytes) {
    Error(reason) -> rejection(reason, "invalid_json")
    Ok(_) -> next(fn() { read_body(req, Some(max_bytes), decoder) })
  }
}

fn read_body(
  req: Request(mist.Connection),
  limit: Option(Int),
  decoder: Decoder(a),
) -> Result(a, ReadError) {
  use stream <- result.try(
    mist.stream(req) |> result.replace_error(InvalidJson),
  )
  use bytes <- result.try(read_chunks(stream, bytes_tree.new(), limit))
  use body <- result.try(
    bit_array.to_string(bytes) |> result.replace_error(InvalidJson),
  )
  json.parse(body, decoder) |> result.replace_error(InvalidJson)
}

fn read_chunks(
  stream: fn(Int) -> Result(mist.Chunk, mist.ReadError),
  body: bytes_tree.BytesTree,
  remaining: Option(Int),
) -> Result(BitArray, ReadError) {
  case stream(read_chunk_bytes) {
    Ok(mist.Chunk(chunk, next)) -> {
      let size = bit_array.byte_size(chunk)
      case remaining {
        Some(n) if size > n -> Error(TooLarge)
        Some(n) ->
          read_chunks(next, bytes_tree.append(body, chunk), Some(n - size))
        None -> read_chunks(next, bytes_tree.append(body, chunk), None)
      }
    }
    Ok(mist.Done) -> Ok(bytes_tree.to_bit_array(body))
    Error(_) -> Error(InvalidJson)
  }
}

pub fn reply(status: Int, body: json.Json) -> Response {
  response.new(status)
  |> response.set_header("content-type", "application/json")
  |> response.set_body(mist.Bytes(bytes_tree.from_string(json.to_string(body))))
}

pub fn error(status: Int, reason: String) -> Response {
  reply(status, json.object([#("error", json.string(reason))]))
}
