import droppass/json_http.{type Response, error, reply}
import droppass/sync_events.{type Bus}
import droppass/sync_http
import gleam/bit_array
import gleam/crypto
import gleam/dynamic/decode.{type Decoder}
import gleam/erlang/process
import gleam/http.{Get, Post, Put}
import gleam/http/request
import gleam/http/response
import gleam/json
import gleam/option.{Some}
import gleam/string
import open_loop/storage/port.{type Storage}
import mist

// The legacy interactive approval window expires after two minutes.
const approval_seconds = 120

type Pending {
  Pending(expires: Int, receipt: String, packet: String)
}

fn pending_decoder() -> Decoder(Pending) {
  use expires <- decode.field("expires", decode.int)
  use receipt <- decode.field("receipt", decode.string)
  use packet <- decode.field("packet", decode.string)
  decode.success(Pending(expires, receipt, packet))
}

fn encode_pending(pending: Pending) -> String {
  json.object([
    #("expires", json.int(pending.expires)),
    #("receipt", json.string(pending.receipt)),
    #("packet", json.string(pending.packet)),
  ])
  |> json.to_string
}

pub fn handle(
  req: request.Request(mist.Connection),
  storage: Storage,
  vault: String,
  id: String,
  action: String,
  bus: Bus,
) -> Response {
  case sync_http.valid_id(vault) && sync_http.valid_id(id) {
    False -> error(400, "invalid_request_id")
    True -> {
      let key = "droppass:approval:" <> vault <> ":" <> id
      let channel = "droppass:wait:" <> string.slice(
        crypto.hash(crypto.Sha256, bit_array.from_string(key)) |> bit_array.base64_url_encode(False),
        0, 32,
      )
      case req.method, action {
        Put, "request" -> with_json(req, pending_decoder(), fn(pending) {
          let ttl = pending.expires - unix_seconds()
          case ttl > 0 && ttl <= approval_seconds && valid_receipt(pending.receipt) {
            False -> error(400, "invalid_request")
            True -> case sync_events.put_once(bus, key, "pending:" <> encode_pending(pending), ttl) {
              Ok(True) -> {
                sync_events.publish_approval(bus, vault, id)
                reply(201, json.null())
              }
              Ok(False) -> error(409, "request_already_exists")
              Error(_) -> error(503, "relay_unavailable")
            }
          }
        })
        Post, "receive" -> with_json(req,
          decode.at(["receipt"], decode.string), fn(receipt) { collect(bus, key, receipt, channel) })
        Get, "request" | Put, "response" -> {
          case sync_http.authorize(req, storage, vault) {
            Error(rejection) -> rejection
            Ok(_) -> case req.method {
              Get -> with_pending(bus, key, fn(_, pending) {
                reply(200, json.object([#("packet", json.string(pending.packet)), #("expires", json.int(pending.expires))]))
              })
              _ -> with_json(req, decode.at(["packet"], decode.string), fn(packet) {
                with_pending(bus, key, fn(value, pending) {
                  transition(bus, key, value, "reply:" <> encode_pending(Pending(..pending, packet:)), channel, json.null())
                })
              })
            }
          }
        }
        _, _ -> error(404, "not_found")
      }
    }
  }
}

fn valid_receipt(value: String) -> Bool {
  case bit_array.base64_decode(value) {
    Ok(bytes) -> bit_array.byte_size(bytes) == 32
    Error(_) -> False
  }
}

fn with_pending(bus: Bus, key: String, next: fn(String, Pending) -> Response) -> Response {
  case sync_events.read_value(bus, key) {
    Ok(Some("pending:" <> raw)) -> case json.parse(raw, pending_decoder()) {
      Ok(pending) -> case pending.expires > unix_seconds() {
        True -> next("pending:" <> raw, pending)
        False -> error(410, "request_expired")
      }
      _ -> error(410, "request_expired")
    }
    Ok(_) -> error(410, "request_unavailable")
    Error(_) -> error(503, "relay_unavailable")
  }
}

type Collection {
  Awaiting(Int)
  Finished(Response)
}

fn collect(bus: Bus, key: String, receipt: String, channel: String) -> Response {
  case read_collection(bus, key, receipt) {
    Finished(response) -> response
    Awaiting(_) -> {
      let subject = process.new_subject()
      let subscription = sync_events.subscribe(bus, channel, fn(message) {
        process.send(subject, message)
      })
      let response = case subscription {
        Ok(_) -> await_collection(bus, key, receipt, subject)
        Error(_) -> disconnected_response()
      }
      sync_events.unsubscribe(bus, channel)
      response
    }
  }
}

fn await_collection(
  bus: Bus,
  key: String,
  receipt: String,
  subject: process.Subject(String),
) -> Response {
  // Recheck after subscription acknowledgment, including a reply that raced
  // subscription or a key that expired before the broker accepted it.
  case read_collection(bus, key, receipt) {
    Finished(response) -> response
    Awaiting(expires) -> {
      let remaining = expires - unix_seconds()
      case remaining > 0 {
        False -> error(410, "request_expired")
        True -> case process.receive(subject, remaining * 1000) {
          Ok("ready") -> await_collection(bus, key, receipt, subject)
          Ok(_) -> disconnected_response()
          Error(_) -> error(410, "request_expired")
        }
      }
    }
  }
}

fn disconnected_response() -> Response {
  error(503, "relay_disconnected")
  |> response.set_header("connection", "close")
}

fn read_collection(bus: Bus, key: String, receipt: String) -> Collection {
  case sync_events.read_value(bus, key) {
    Ok(Some("pending:" <> raw)) -> case json.parse(raw, pending_decoder()) {
      Ok(pending) -> case receipt_matches(receipt, pending) {
        True -> Awaiting(pending.expires)
        False -> Finished(error(410, "request_unavailable"))
      }
      _ -> Finished(error(410, "request_unavailable"))
    }
    Ok(Some("reply:" <> raw)) -> case json.parse(raw, pending_decoder()) {
      Ok(pending) -> case receipt_matches(receipt, pending) {
        True -> Finished(transition(bus, key, "reply:" <> raw, "consumed", "",
          json.object([#("packet", json.string(pending.packet))])))
        False -> Finished(error(410, "request_unavailable"))
      }
      _ -> Finished(error(410, "request_unavailable"))
    }
    Ok(_) -> Finished(error(410, "request_unavailable"))
    Error(_) -> Finished(disconnected_response())
  }
}

fn receipt_matches(receipt: String, pending: Pending) -> Bool {
  pending.expires > unix_seconds()
  && crypto.secure_compare(bit_array.from_string(receipt), bit_array.from_string(pending.receipt))
}

fn transition(bus: Bus, key: String, previous: String, next: String, channel: String, body: json.Json) -> Response {
  case sync_events.replace_value(bus, key, previous, next, channel) {
    Ok(True) -> reply(200, body)
    Ok(False) -> error(410, "request_unavailable")
    Error(_) -> error(503, "relay_unavailable")
  }
}

fn with_json(req: request.Request(mist.Connection), decoder: Decoder(a), next: fn(a) -> Response) -> Response {
  case request.get_header(req, "content-type") {
    Ok("application/json") ->
      case json_http.read(req, decoder) {
        Ok(value) -> next(value)
        Error(_) -> error(400, "invalid_request")
      }
    _ -> error(400, "invalid_request")
  }
}

@external(erlang, "droppass_remote_clock", "unix_seconds")
fn unix_seconds() -> Int
