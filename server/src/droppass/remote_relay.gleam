import droppass/json_http.{type Response, error, reply}
import droppass/sync_events.{type Bus}
import droppass/sync_http
import droppass/sync_store
import gleam/bit_array
import gleam/crypto
import gleam/dynamic/decode.{type Decoder}
import gleam/erlang/process
import gleam/http.{Delete, Get, Post, Put}
import gleam/http/request
import gleam/http/response
import gleam/int
import gleam/json
import gleam/option.{Some}
import gleam/string
import gleam/result
import open_loop/storage/port.{type Storage}
import mist

// The legacy interactive approval window expires after two minutes.
const approval_seconds = 120

const clock_skew_seconds = 30

const max_pending_approvals = 16

const max_pending_per_agent = 4

const agent_code_seconds = 300

const max_pending_agent_codes = 16

const agent_register_max_bytes = 8_192

const agent_key_bytes = 2592

const agent_sig_bytes = 4627

const agent_code_length = 12

const approval_max_bytes = 65_536

// `lease` is an unauthenticated capability hint from the CLI. Dropping it
// only withholds a lease, and an older CLI never sets it.
type Pending {
  Pending(
    expires: Int,
    receipt: String,
    packet: String,
    lease: Bool,
    agent_fp: String,
  )
}

type IncomingRequest {
  IncomingRequest(
    expires: Int,
    receipt: String,
    packet: String,
    lease: Bool,
    agent_pk: String,
    agent_sig: String,
  )
}

type AgentRegistration {
  AgentRegistration(code: String, agent_pk: String)
}

fn incoming_request_decoder() -> Decoder(IncomingRequest) {
  use expires <- decode.field("expires", decode.int)
  use receipt <- decode.field("receipt", decode.string)
  use packet <- decode.field("packet", decode.string)
  use lease <- decode.optional_field("lease", False, decode.bool)
  use agent_pk <- decode.optional_field("agent_pk", "", decode.string)
  use agent_sig <- decode.optional_field("agent_sig", "", decode.string)
  decode.success(IncomingRequest(
    expires,
    receipt,
    packet,
    lease,
    agent_pk,
    agent_sig,
  ))
}

fn pending_decoder() -> Decoder(Pending) {
  use expires <- decode.field("expires", decode.int)
  use receipt <- decode.field("receipt", decode.string)
  use packet <- decode.field("packet", decode.string)
  use lease <- decode.optional_field("lease", False, decode.bool)
  use agent_fp <- decode.optional_field("agent_fp", "", decode.string)
  decode.success(Pending(expires, receipt, packet, lease, agent_fp))
}

fn registration_decoder() -> Decoder(AgentRegistration) {
  use code <- decode.field("code", decode.string)
  use agent_pk <- decode.field("agent_pk", decode.string)
  decode.success(AgentRegistration(code, agent_pk))
}

fn encode_pending(pending: Pending) -> String {
  json.object([
    #("expires", json.int(pending.expires)),
    #("receipt", json.string(pending.receipt)),
    #("packet", json.string(pending.packet)),
    #("lease", json.bool(pending.lease)),
    #("agent_fp", json.string(pending.agent_fp)),
  ])
  |> json.to_string
}

pub fn handle_agents(
  req: request.Request(mist.Connection),
  storage: Storage,
  vault: String,
  action: String,
  bus: Bus,
) -> Response {
  case sync_http.valid_id(vault) {
    False -> error(400, "invalid_vault_id")
    True ->
      case req.method, action {
        Post, "codes" ->
          case sync_http.authorize(req, storage, vault) {
            Error(rejection) -> rejection
            Ok(_) -> issue_agent_code(bus, vault)
          }
        Post, "register" -> {
          use reg <- with_json_limited(
            req,
            agent_register_max_bytes,
            fn() { Ok(Nil) },
            registration_decoder(),
          )
          register_agent(storage, bus, vault, reg)
        }
        _, _ -> error(404, "not_found")
      }
  }
}

fn agent_code_alphabet() -> List(String) {
  [
    "A", "B", "C", "D", "E", "F", "G", "H", "J", "K", "L", "M", "N", "P", "Q",
    "R", "S", "T", "U", "V", "W", "X", "Y", "Z", "2", "3", "4", "5", "6", "7",
    "8", "9",
  ]
}

fn pick_code_char(byte: Int) -> String {
  let index = int.bitwise_and(byte, 31)
  case drop_at(agent_code_alphabet(), index) {
    Ok(ch) -> ch
    Error(_) -> "A"
  }
}

fn drop_at(items: List(String), index: Int) -> Result(String, Nil) {
  case items, index {
    [head, ..], 0 -> Ok(head)
    [_, ..tail], n if n > 0 -> drop_at(tail, n - 1)
    _, _ -> Error(Nil)
  }
}

fn generate_code(bytes: BitArray, acc: String) -> String {
  case bytes {
    <<byte, rest:bytes>> -> generate_code(rest, acc <> pick_code_char(byte))
    _ -> acc
  }
}

fn normalize_code(raw: String) -> Result(String, Nil) {
  let code =
    raw
    |> string.trim
    |> string.uppercase
    |> string.replace("-", "")
  case string.length(code) == agent_code_length {
    False -> Error(Nil)
    True -> {
      let valid =
        string.to_graphemes(code)
        |> all_in_alphabet(agent_code_alphabet())
      case valid {
        True -> Ok(code)
        False -> Error(Nil)
      }
    }
  }
}

fn all_in_alphabet(chars: List(String), alphabet: List(String)) -> Bool {
  case chars {
    [] -> True
    [head, ..tail] ->
      case contains_str(alphabet, head) {
        True -> all_in_alphabet(tail, alphabet)
        False -> False
      }
  }
}

fn contains_str(items: List(String), target: String) -> Bool {
  case items {
    [] -> False
    [head, ..tail] ->
      case head == target {
        True -> True
        False -> contains_str(tail, target)
      }
  }
}

fn agent_code_key(vault: String, code: String) -> String {
  "droppass:agent_code:" <> vault <> ":" <> code
}

fn agent_code_slot(vault: String, code: String) -> #(String, String) {
  #("droppass:agent_codes:" <> vault, code)
}

fn agent_fingerprint_hex(agent_pk: BitArray) -> String {
  crypto.hash(crypto.Sha256, agent_pk)
  |> bit_array.base16_encode
  |> string.lowercase
}

fn decode_agent_pk(encoded: String) -> Result(BitArray, Nil) {
  use raw <- result.try(bit_array.base64_decode(encoded))
  case bit_array.byte_size(raw) == agent_key_bytes {
    True -> Ok(raw)
    False -> Error(Nil)
  }
}

fn decode_agent_sig(encoded: String) -> Result(BitArray, Nil) {
  use raw <- result.try(bit_array.base64_decode(encoded))
  case bit_array.byte_size(raw) == agent_sig_bytes {
    True -> Ok(raw)
    False -> Error(Nil)
  }
}

pub fn relay_submit_message(
  vault: String,
  id: String,
  expires: Int,
  receipt: String,
  packet: String,
) -> BitArray {
  let domain = <<"droppass/remote-relay-submit/v1":utf8>>
  let packet_hash =
    crypto.hash(crypto.Sha256, bit_array.from_string(packet))
    |> bit_array.base16_encode
    |> string.lowercase
  let payload =
    vault
    <> "|"
    <> id
    <> "|"
    <> int.to_string(expires)
    <> "|"
    <> receipt
    <> "|"
    <> packet_hash
  <<bit_array.byte_size(domain):8, domain:bits, payload:utf8>>
}

pub fn verify_agent_submit(
  vault: String,
  id: String,
  expires: Int,
  receipt: String,
  packet: String,
  signature: BitArray,
  public_key: BitArray,
) -> Bool {
  let framed = relay_submit_message(vault, id, expires, receipt, packet)
  mldsa87_verify(framed, signature, public_key)
}

@external(erlang, "droppass_mldsa_ffi", "supported")
pub fn mldsa87_supported() -> Bool

@external(erlang, "droppass_mldsa_ffi", "verify")
fn mldsa87_verify(
  message: BitArray,
  signature: BitArray,
  public_key: BitArray,
) -> Bool

fn agent_object_path(vault: String, generation: String, fp: String) -> String {
  "vaults/" <> sync_store.object_namespace(vault, generation) <> "/agents/" <> fp
}

fn issue_agent_code(bus: Bus, vault: String) -> Response {
  let code = generate_code(crypto.strong_random_bytes(agent_code_length), "")
  case sync_events.put_once_capped(
    bus,
    agent_code_slot(vault, code),
    agent_code_key(vault, code),
    "active",
    agent_code_seconds,
    max_pending_agent_codes,
  ) {
    Ok(sync_events.Created) ->
      reply(
        201,
        json.object([
          #("code", json.string(code)),
          #("expires", json.int(unix_seconds() + agent_code_seconds)),
        ]),
      )
    Ok(sync_events.RateLimited) ->
      error(429, "rate_limited") |> response.set_header("retry-after", "1")
    Ok(sync_events.Duplicate) -> issue_agent_code(bus, vault)
    Error(_) -> error(503, "relay_unavailable")
  }
}

fn register_agent(
  storage: Storage,
  bus: Bus,
  vault: String,
  reg: AgentRegistration,
) -> Response {
  case normalize_code(reg.code), decode_agent_pk(reg.agent_pk) {
    Error(_), _ -> error(403, "invalid_registration_code")
    _, Error(_) -> error(400, "invalid_agent_key")
    Ok(code), Ok(pk_bytes) ->
      case sync_store.read_head(storage, vault) {
        Error(reason) -> sync_http.sync_error(reason)
        Ok(#(head, _)) -> {
          case sync_events.replace_value(
            bus,
            agent_code_key(vault, code),
            "active",
            "used",
            "",
            agent_code_slot(vault, code),
          ) {
            Error(_) -> error(503, "relay_unavailable")
            Ok(False) -> error(403, "invalid_registration_code")
            Ok(True) -> {
              let fp = agent_fingerprint_hex(pk_bytes)
              let record =
                json.object([
                  #("v", json.int(1)),
                  #("agent_pk", json.string(reg.agent_pk)),
                  #("fingerprint", json.string(fp)),
                ])
                |> json.to_string
                |> bit_array.from_string
              let path = agent_object_path(vault, head.generation, fp)
              case storage.put_if_none_match(path, record) {
                Ok(_) ->
                  reply(201, json.object([#("agent_fingerprint", json.string(fp))]))
                Error(port.PreconditionFailed) ->
                  reply(200, json.object([#("agent_fingerprint", json.string(fp))]))
                Error(err) -> sync_http.sync_error(sync_store.Backend(err))
              }
            }
          }
        }
      }
  }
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
        Put, "request" -> {
          use incoming <- with_json(req, fn() { Ok(Nil) }, incoming_request_decoder())
          let ttl = incoming.expires - unix_seconds()
          case ttl > 0 && ttl <= approval_seconds + clock_skew_seconds && valid_receipt(incoming.receipt) {
            False -> error(400, "invalid_request")
            True ->
              case incoming.agent_pk {
                "" -> error(403, "agent_not_registered")
                encoded ->
                  case decode_agent_pk(encoded) {
                    Error(_) -> error(400, "invalid_agent_key")
                    Ok(pk_bytes) ->
                      case sync_store.read_head(storage, vault) {
                        Error(reason) -> sync_http.sync_error(reason)
                        Ok(#(head, _)) -> {
                          let fp = agent_fingerprint_hex(pk_bytes)
                          case storage.stat(agent_object_path(vault, head.generation, fp)) {
                            Error(port.NotFound) -> error(403, "agent_not_registered")
                            Error(err) -> sync_http.sync_error(sync_store.Backend(err))
                            Ok(_) ->
                              case decode_agent_sig(incoming.agent_sig) {
                                Error(_) -> error(403, "invalid_agent_signature")
                                Ok(sig_bytes) ->
                                  case verify_agent_submit(
                                    vault,
                                    id,
                                    incoming.expires,
                                    incoming.receipt,
                                    incoming.packet,
                                    sig_bytes,
                                    pk_bytes,
                                  ) {
                                    False -> error(403, "invalid_agent_signature")
                                    True -> {
                                      let pending = Pending(
                                        incoming.expires,
                                        incoming.receipt,
                                        incoming.packet,
                                        incoming.lease,
                                        fp,
                                      )
                                      register(bus, vault, head.generation, key, id, pending)
                                    }
                                  }
                              }
                          }
                        }
                      }
                  }
              }
          }
        }
        Post, "receive" -> with_json(req, fn() { Ok(Nil) },
          decode.at(["receipt"], decode.string), fn(receipt) { collect(bus, key, receipt, channel) })
        Delete, "request" ->
          case sync_http.authorize(req, storage, vault) {
            Error(rejection) -> rejection
            Ok(_) -> discard_pending(bus, vault, id, key, channel, slot(vault, id))
          }
        Get, "request" ->
          case sync_http.authorize(req, storage, vault) {
            Error(rejection) -> rejection
            Ok(_) -> with_pending(bus, key, fn(_, pending) {
              reply(200, json.object([
                #("packet", json.string(pending.packet)), #("expires", json.int(pending.expires)),
                #("lease", json.bool(pending.lease)),
              ]))
            })
          }
        Put, "response" -> {
          let authorize = fn() { sync_http.authorize(req, storage, vault) |> result.replace(Nil) }
          use packet <- with_json(req, authorize, decode.at(["packet"], decode.string))
          respond(bus, vault, id, key, channel, packet)
        }
        _, _ -> error(404, "not_found")
      }
    }
  }
}

fn slot(vault: String, id: String) -> #(String, String) {
  #("droppass:approval_pending:" <> vault, id)
}

fn agent_marker_key(vault: String, id: String) -> String {
  "droppass:approval_agent:" <> vault <> ":" <> id
}

fn agent_slot(vault: String, fp: String, id: String) -> #(String, String) {
  #("droppass:approval_agent_pending:" <> vault <> ":" <> fp, id)
}

fn release_agent_slot(bus: Bus, vault: String, id: String, fp: String) -> Nil {
  case fp {
    "" -> Nil
    _ -> {
      let _ = sync_events.delete_value(
        bus,
        agent_marker_key(vault, id),
        "1",
        agent_slot(vault, fp, id),
      )
      Nil
    }
  }
}

fn register(
  bus: Bus, vault: String, generation: String, key: String, id: String, pending: Pending,
) -> Response {
  // Storage lookup may have consumed the remainder of the signed window.
  let remaining =
    int.min(pending.expires - unix_seconds(), approval_seconds + clock_skew_seconds)
  case remaining > 0 {
    False -> error(400, "invalid_request")
    True ->
      case sync_events.put_once_capped(
        bus,
        agent_slot(vault, pending.agent_fp, id),
        agent_marker_key(vault, id),
        "1",
        remaining,
        max_pending_per_agent,
      ) {
        Ok(sync_events.RateLimited) ->
          error(429, "agent_rate_limited") |> response.set_header("retry-after", "1")
        Ok(sync_events.Duplicate) -> error(409, "request_already_exists")
        Error(_) -> error(503, "relay_unavailable")
        Ok(sync_events.Created) ->
          case sync_events.put_once_capped(
            bus, slot(vault, id), key, "pending:" <> encode_pending(pending), remaining, max_pending_approvals,
          ) {
            Ok(sync_events.Created) -> {
              sync_events.publish_approval(bus, vault, generation, id)
              reply(201, json.null())
            }
            Ok(sync_events.RateLimited) -> {
              release_agent_slot(bus, vault, id, pending.agent_fp)
              error(429, "rate_limited") |> response.set_header("retry-after", "1")
            }
            Ok(sync_events.Duplicate) -> {
              release_agent_slot(bus, vault, id, pending.agent_fp)
              error(409, "request_already_exists")
            }
            Error(_) -> {
              release_agent_slot(bus, vault, id, pending.agent_fp)
              error(503, "relay_unavailable")
            }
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

// Discard by exact pending value even at the signed expiry boundary.
// A concurrent answer or collection must win over a stale discard.
fn discard_pending(bus: Bus, vault: String, id: String, key: String, channel: String, release: #(String, String)) -> Response {
  case sync_events.read_value(bus, key) {
    Ok(Some("pending:" <> raw)) -> {
      let resp = transition(bus, key, "pending:" <> raw, "consumed", channel, release, json.null())
      case resp.status == 200, json.parse(raw, pending_decoder()) {
        True, Ok(pending) -> release_agent_slot(bus, vault, id, pending.agent_fp)
        _, _ -> Nil
      }
      resp
    }
    Ok(_) -> error(410, "request_unavailable")
    Error(_) -> error(503, "relay_unavailable")
  }
}

fn respond(bus: Bus, vault: String, id: String, key: String, channel: String, packet: String) -> Response {
  case sync_events.read_value(bus, key) {
    Ok(Some("pending:" <> raw)) -> case json.parse(raw, pending_decoder()) {
      Ok(pending) -> case pending.expires > unix_seconds() {
        False -> error(410, "request_expired")
        True -> {
          let next = "reply:" <> encode_pending(Pending(..pending, packet:))
          case sync_events.replace_value(bus, key, "pending:" <> raw, next, channel, slot(vault, id)) {
            Ok(True) -> {
              release_agent_slot(bus, vault, id, pending.agent_fp)
              reply(200, json.null())
            }
            Ok(False) ->
              case sync_events.read_value(bus, key) {
                Ok(Some("reply:" <> _)) | Ok(Some("consumed")) -> error(409, "request_already_answered")
                Ok(_) -> error(410, "request_unavailable")
                Error(_) -> error(503, "relay_unavailable")
              }
            Error(_) -> error(503, "relay_unavailable")
          }
        }
      }
      _ -> error(410, "request_expired")
    }
    Ok(Some("reply:" <> _)) | Ok(Some("consumed")) -> error(409, "request_already_answered")
    Ok(_) -> error(410, "request_unavailable")
    Error(_) -> error(503, "relay_unavailable")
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
      let remaining =
        int.min(expires - unix_seconds(), approval_seconds + clock_skew_seconds)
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
        True -> Finished(transition(bus, key, "reply:" <> raw, "consumed", "", #("", ""),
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

fn transition(bus: Bus, key: String, previous: String, next: String, channel: String, release: #(String, String), body: json.Json) -> Response {
  case sync_events.replace_value(bus, key, previous, next, channel, release) {
    Ok(True) -> reply(200, body)
    Ok(False) -> error(410, "request_unavailable")
    Error(_) -> error(503, "relay_unavailable")
  }
}

fn with_json(req: request.Request(mist.Connection), authorize: fn() -> Result(Nil, Response),
  decoder: Decoder(a), next: fn(a) -> Response) -> Response {
  with_json_limited(req, approval_max_bytes, authorize, decoder, next)
}

fn with_json_limited(req: request.Request(mist.Connection), limit: Int, authorize: fn() -> Result(Nil, Response),
  decoder: Decoder(a), next: fn(a) -> Response) -> Response {
  use read <- json_http.with_limited(req, limit, decoder)
  case authorize(), request.get_header(req, "content-type") {
    Error(rejection), _ -> rejection
    Ok(_), Ok("application/json") ->
      case read() {
        Ok(value) -> next(value)
        Error(reason) -> json_http.rejection(reason, "invalid_request")
      }
    _, _ -> error(400, "invalid_request")
  }
}

@external(erlang, "droppass_remote_clock", "unix_seconds")
fn unix_seconds() -> Int
