import droppass/sync_store
import gleam/erlang/process
import gleam/http/request.{type Request}
import gleam/http/response.{type Response}
import gleam/int
import gleam/json
import gleam/option.{Some}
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

pub fn local_supervised() -> supervision.ChildSpecification(Nil) {
  supervision.worker(start_local)
}

pub fn redis_supervised(
  config: RedisConfig,
) -> supervision.ChildSpecification(RedisClient) {
  supervision.worker(fn() {
    start_redis(config, True) |> result.map_error(actor.InitFailed)
  })
}

pub fn publish(bus: Bus, vault: String, sequence: Int) -> Nil {
  case bus {
    Local -> publish_local(vault, sequence)
    Redis ->
      redis_cast(redis_client(), [
        "PUBLISH",
        channel(vault),
        int.to_string(sequence),
      ])
  }
}

pub fn publish_approval(vault: String, id: String) -> Nil {
  redis_cast(redis_client(), ["PUBLISH", channel(vault), id])
}

type Notification {
  Head(Int)
  Approval(String)
  Disconnected
}

fn subscribe(
  bus: Bus,
  vault: String,
  handler: fn(String) -> Nil,
) -> Result(Nil, String) {
  case bus {
    Local -> subscribe_local(vault, handler)
    Redis -> subscribe_redis(redis_client(), channel(vault), handler)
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
    on_init: fn(conn) {
      let subject = process.new_subject()
      let subscribed =
        subscribe(bus, vault, fn(payload) {
          case int.parse(payload), string.length(payload) {
            _, 32 -> process.send(subject, Approval(payload))
            Ok(-1), _ -> process.send(subject, Disconnected)
            Ok(head), _ -> process.send(subject, Head(head))
            Error(_), _ -> Nil
          }
        })
      let ready = case subscribed, sync_store.read_head(storage, vault) {
        Ok(_), Ok(#(head, _)) ->
          mist.send_text_frame(conn, frame(head.state.sequence))
        _, _ -> {
          process.send(subject, Disconnected)
          mist.send_text_frame(conn, "{\"error\":\"events_unavailable\"}")
        }
      }
      let _ = ready
      #(Nil, Some(process.new_selector() |> process.select(subject)))
    },
    on_close: fn(_) { Nil },
    handler: fn(state, msg, conn) {
      case msg {
        mist.Custom(Disconnected) -> mist.stop()
        mist.Custom(notification) -> {
          let message = case notification {
            Head(head) -> frame(head)
            Approval(id) -> json.object([#("approval", json.string(id))]) |> json.to_string
            Disconnected -> ""
          }
          case mist.send_text_frame(conn, message) {
            Ok(_) -> mist.continue(state)
            Error(_) -> mist.stop()
          }
        }
        _ -> mist.continue(state)
      }
    },
  )
}

@external(erlang, "droppass_bus_ffi", "start")
fn start_local() -> actor.StartResult(Nil)

@external(erlang, "droppass_bus_ffi", "subscribe")
fn subscribe_local(
  vault: String,
  handler: fn(String) -> Nil,
) -> Result(Nil, String)

@external(erlang, "droppass_bus_ffi", "publish")
fn publish_local(vault: String, sequence: Int) -> Nil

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
