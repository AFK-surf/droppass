//// JSON endpoints share Mist's framed stream. The read size is a working
//// buffer, independent of the length of the JSON document being decoded.

import gleam/bit_array
import gleam/bytes_tree
import gleam/dynamic/decode.{type Decoder}
import gleam/http/request.{type Request}
import gleam/http/response
import gleam/json
import gleam/result
import mist

pub type Response =
  response.Response(mist.ResponseData)

pub fn empty(status: Int) -> Response {
  response.new(status) |> response.set_body(mist.Bytes(bytes_tree.new()))
}

const read_chunk_bytes = 16_384

pub fn read(
  req: Request(mist.Connection),
  decoder: Decoder(a),
) -> Result(a, Nil) {
  use stream <- result.try(mist.stream(req) |> result.replace_error(Nil))
  use bytes <- result.try(read_chunks(stream, bytes_tree.new()))
  use body <- result.try(bit_array.to_string(bytes))
  json.parse(body, decoder) |> result.replace_error(Nil)
}

fn read_chunks(
  stream: fn(Int) -> Result(mist.Chunk, mist.ReadError),
  body: bytes_tree.BytesTree,
) -> Result(BitArray, Nil) {
  case stream(read_chunk_bytes) {
    Ok(mist.Chunk(chunk, next)) ->
      read_chunks(next, bytes_tree.append(body, chunk))
    Ok(mist.Done) -> Ok(bytes_tree.to_bit_array(body))
    Error(_) -> Error(Nil)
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
