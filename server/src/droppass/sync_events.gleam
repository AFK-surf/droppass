import droppass/sync_http
import droppass/sync_store
import gleam/erlang/process
import gleam/http/request.{type Request}
import gleam/http/response.{type Response}
import gleam/int
import gleam/json
import gleam/option.{type Option, Some}
import gleam/otp/actor
import gleam/otp/supervision
import gleam/result
import mist
import open_loop/storage/port.{type Storage}

pub type RedisConfig

pub type RedisClient

pub type Bus {
  Local
  Redis
}

pub fn parse(endpoint: String) -> Result(RedisConfig, String) {
  parse_redis(endpoint) |> result.replace_error("invalid DROPPASS_REDIS_URL")
}

@external(erlang, "droppass_bus_ffi", "start")
pub fn start_local() -> Result(Nil, String)

pub fn redis_supervised(
  config: RedisConfig,
) -> supervision.ChildSpecification(RedisClient) {
  supervision.worker(fn() {
    start_redis(config, True) |> result.map_error(actor.InitFailed)
  })
}

pub fn publish(
  bus: Bus,
  vault: String,
  generation: String,
  sequence: Int,
) -> Nil {
  publish_payload(
    bus,
    channel(vault, generation),
    "head:" <> int.to_string(sequence),
  )
}

pub fn publish_approval(
  bus: Bus,
  vault: String,
  generation: String,
  id: String,
) -> Nil {
  publish_payload(bus, channel(vault, generation), "approval:" <> id)
}

fn publish_payload(bus: Bus, channel: String, payload: String) -> Nil {
  case bus {
    Local -> publish_local(channel, payload)
    Redis -> redis_cast(redis_client(), ["PUBLISH", channel, payload])
  }
}

pub type Registration {
  Created
  Duplicate
  RateLimited
}

pub fn put_once_capped(
  bus: Bus,
  slot: #(String, String),
  key: String,
  value: String,
  ttl: Int,
  limit: Int,
) -> Result(Registration, String) {
  case bus {
    Local -> local_put_once_capped(slot, key, value, ttl, limit)
    Redis -> redis_put_once_capped(slot, key, value, ttl, limit)
  }
}

pub fn read_value(bus: Bus, key: String) -> Result(Option(String), String) {
  case bus {
    Local -> local_read_value(key)
    Redis -> redis_read_value(key)
  }
}

pub fn replace_value(
  bus: Bus,
  key: String,
  previous: String,
  next: String,
  channel: String,
  release: #(String, String),
) -> Result(Bool, String) {
  case bus {
    Local -> local_replace_value(key, previous, next, channel, release)
    Redis -> redis_replace_value(key, previous, next, channel, release)
  }
}

pub fn delete_value(
  bus: Bus,
  key: String,
  previous: String,
  release: #(String, String),
) -> Result(Bool, String) {
  case bus {
    Local -> local_delete_value(key, previous, release)
    Redis -> redis_delete_value(key, previous, release)
  }
}

pub fn unsubscribe(bus: Bus, channel: String) -> Nil {
  case bus {
    Local -> unsubscribe_local(channel)
    Redis -> unsubscribe_redis(channel)
  }
}

type Notification {
  Head(Int)
  Approval(String)
  Disconnected
  AuthenticationExpired
}

type ConnectionState {
  AwaitingBearer(process.Subject(Notification), process.Timer)
  Subscribed
}

pub fn subscribe(
  bus: Bus,
  channel: String,
  handler: fn(String) -> Nil,
) -> Result(Nil, String) {
  case bus {
    Local -> subscribe_local(channel, handler)
    Redis -> subscribe_redis(redis_client(), channel, handler)
  }
}

pub fn disconnect(bus: Bus, vault: String, generation: String) -> Nil {
  publish_payload(bus, channel(vault, generation), "disconnect")
}

fn channel(vault: String, generation: String) -> String {
  "droppass:sync:" <> vault <> ":" <> generation
}

fn frame(head: Int) -> String {
  json.object([#("head", json.int(head))]) |> json.to_string
}

pub fn websocket(
  req: Request(mist.Connection),
  bus: Bus,
  storage: Storage,
  vault: String,
) -> Response(mist.ResponseData) {
  mist.websocket(
    request: req,
    on_init: fn(_) {
      let subject = process.new_subject()
      // Match the existing 15 s client upgrade deadline.
      let timer = process.send_after(subject, 15_000, AuthenticationExpired)
      #(
        AwaitingBearer(subject, timer),
        Some(process.new_selector() |> process.select(subject)),
      )
    },
    on_close: fn(state) {
      case state {
        AwaitingBearer(_, timer) -> {
          let _ = process.cancel_timer(timer)
          Nil
        }
        Subscribed -> Nil
      }
    },
    handler: fn(state, msg, conn) {
      case state, msg {
        AwaitingBearer(subject, timer), mist.Text(bearer) -> {
          case process.cancel_timer(timer) {
            process.TimerNotFound -> mist.stop()
            process.Cancelled(_) ->
              case
                authenticate_and_subscribe(storage, bus, vault, bearer, subject)
              {
                Ok(head) ->
                  case mist.send_text_frame(conn, frame(head)) {
                    Ok(_) -> mist.continue(Subscribed)
                    Error(_) -> mist.stop()
                  }
                Error(_) -> mist.stop()
              }
          }
        }
        AwaitingBearer(_, _), _ -> mist.stop()
        Subscribed, mist.Custom(AuthenticationExpired) -> mist.continue(state)
        Subscribed, mist.Custom(Disconnected) -> mist.stop()
        Subscribed, mist.Custom(notification) -> {
          let message = case notification {
            Head(head) -> frame(head)
            Approval(id) ->
              json.object([#("approval", json.string(id))]) |> json.to_string
            Disconnected | AuthenticationExpired -> ""
          }
          case mist.send_text_frame(conn, message) {
            Ok(_) -> mist.continue(state)
            Error(_) -> mist.stop()
          }
        }
        Subscribed, mist.Text("ping") ->
          case mist.send_text_frame(conn, "{\"pong\":true}") {
            Ok(_) -> mist.continue(state)
            Error(_) -> mist.stop()
          }
        Subscribed, _ -> mist.continue(state)
      }
    },
  )
}

fn authenticate_and_subscribe(
  storage: Storage,
  bus: Bus,
  vault: String,
  bearer: String,
  subject: process.Subject(Notification),
) -> Result(Int, Nil) {
  use head <- result.try(sync_http.authorize_event_bearer(
    storage,
    vault,
    bearer,
  ))
  use _ <- result.try(
    subscribe(bus, channel(vault, head.generation), fn(payload) {
      case payload {
        "disconnect" -> process.send(subject, Disconnected)
        "approval:" <> id ->
          case sync_http.valid_id(id) {
            True -> process.send(subject, Approval(id))
            False -> Nil
          }
        "head:" <> raw ->
          case int.parse(raw) {
            Ok(n) if n >= 0 -> process.send(subject, Head(n))
            _ -> Nil
          }
        _ -> Nil
      }
    })
    |> result.replace_error(Nil),
  )
  // A concurrent commit is queued or reflected here. Reject a replacement
  // generation even if deletion raced subscription acknowledgement.
  case sync_store.read_head(storage, vault) {
    Ok(#(current, _)) if current.generation == head.generation ->
      Ok(current.state.sequence)
    _ -> Error(Nil)
  }
}

@external(erlang, "droppass_bus_ffi", "subscribe")
fn subscribe_local(
  vault: String,
  handler: fn(String) -> Nil,
) -> Result(Nil, String)

@external(erlang, "droppass_bus_ffi", "publish")
fn publish_local(channel: String, payload: String) -> Nil

@external(erlang, "open_loop_redis_ffi", "parse_url")
fn parse_redis(url: String) -> Result(RedisConfig, String)

@external(erlang, "open_loop_redis_ffi", "start")
fn start_redis(
  config: RedisConfig,
  named: Bool,
) -> Result(actor.Started(RedisClient), String)

@external(erlang, "open_loop_redis_ffi", "named")
fn redis_client() -> RedisClient

@external(erlang, "open_loop_redis_ffi", "cast_command")
fn redis_cast(client: RedisClient, args: List(String)) -> Nil

@external(erlang, "open_loop_redis_ffi", "subscribe")
fn subscribe_redis(
  client: RedisClient,
  channel: String,
  handler: fn(String) -> Nil,
) -> Result(Nil, String)

@external(erlang, "droppass_bus_ffi", "put_once_capped")
fn local_put_once_capped(
  slot: #(String, String),
  key: String,
  value: String,
  ttl: Int,
  limit: Int,
) -> Result(Registration, String)

@external(erlang, "droppass_bus_ffi", "read_value")
fn local_read_value(key: String) -> Result(Option(String), String)

@external(erlang, "droppass_bus_ffi", "replace_value")
fn local_replace_value(
  key: String,
  previous: String,
  next: String,
  channel: String,
  release: #(String, String),
) -> Result(Bool, String)

@external(erlang, "droppass_bus_ffi", "delete_value")
fn local_delete_value(
  key: String,
  previous: String,
  release: #(String, String),
) -> Result(Bool, String)

@external(erlang, "open_loop_redis_ffi", "delete_value")
fn redis_delete_value(
  key: String,
  previous: String,
  release: #(String, String),
) -> Result(Bool, String)

@external(erlang, "droppass_bus_ffi", "unsubscribe")
fn unsubscribe_local(channel: String) -> Nil

@external(erlang, "open_loop_redis_ffi", "put_once_capped")
fn redis_put_once_capped(
  slot: #(String, String),
  key: String,
  value: String,
  ttl: Int,
  limit: Int,
) -> Result(Registration, String)

@external(erlang, "open_loop_redis_ffi", "read_value")
fn redis_read_value(key: String) -> Result(Option(String), String)

@external(erlang, "open_loop_redis_ffi", "replace_value")
fn redis_replace_value(
  key: String,
  previous: String,
  next: String,
  channel: String,
  release: #(String, String),
) -> Result(Bool, String)

@external(erlang, "open_loop_redis_ffi", "unsubscribe")
fn unsubscribe_redis(channel: String) -> Nil
