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
import gleam/string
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

pub fn publish(bus: Bus, vault: String, sequence: Int) -> Nil {
  publish_payload(bus, channel(vault), int.to_string(sequence))
}

pub fn publish_approval(bus: Bus, vault: String, id: String) -> Nil {
  publish_payload(bus, channel(vault), id)
}

fn publish_payload(bus: Bus, channel: String, payload: String) -> Nil {
  case bus {
    Local -> publish_local(channel, payload)
    Redis -> redis_cast(redis_client(), ["PUBLISH", channel, payload])
  }
}

pub fn put_once(
  bus: Bus,
  key: String,
  value: String,
  ttl: Int,
) -> Result(Bool, String) {
  case bus {
    Local -> local_put_once(key, value, ttl)
    Redis -> redis_put_once(key, value, ttl)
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
) -> Result(Bool, String) {
  case bus {
    Local -> local_replace_value(key, previous, next, channel)
    Redis -> redis_replace_value(key, previous, next, channel)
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

fn channel(vault: String) -> String {
  "droppass:sync:" <> vault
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
  use _ <- result.try(sync_http.authorize_event_bearer(storage, vault, bearer))
  use _ <- result.try(
    subscribe(bus, channel(vault), fn(payload) {
      case int.parse(payload), string.length(payload) {
        _, 32 -> process.send(subject, Approval(payload))
        Ok(-1), _ -> process.send(subject, Disconnected)
        Ok(head), _ -> process.send(subject, Head(head))
        Error(_), _ -> Nil
      }
    })
    |> result.replace_error(Nil),
  )
  // Read after subscribing so a concurrent commit is in the head or queued.
  sync_store.read_head(storage, vault)
  |> result.map(fn(value) { value.0.state.sequence })
  |> result.replace_error(Nil)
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

@external(erlang, "droppass_bus_ffi", "put_once")
fn local_put_once(key: String, value: String, ttl: Int) -> Result(Bool, String)

@external(erlang, "droppass_bus_ffi", "read_value")
fn local_read_value(key: String) -> Result(Option(String), String)

@external(erlang, "droppass_bus_ffi", "replace_value")
fn local_replace_value(
  key: String,
  previous: String,
  next: String,
  channel: String,
) -> Result(Bool, String)

@external(erlang, "droppass_bus_ffi", "unsubscribe")
fn unsubscribe_local(channel: String) -> Nil

@external(erlang, "open_loop_redis_ffi", "put_once")
fn redis_put_once(key: String, value: String, ttl: Int) -> Result(Bool, String)

@external(erlang, "open_loop_redis_ffi", "read_value")
fn redis_read_value(key: String) -> Result(Option(String), String)

@external(erlang, "open_loop_redis_ffi", "replace_value")
fn redis_replace_value(
  key: String,
  previous: String,
  next: String,
  channel: String,
) -> Result(Bool, String)

@external(erlang, "open_loop_redis_ffi", "unsubscribe")
fn unsubscribe_redis(channel: String) -> Nil
