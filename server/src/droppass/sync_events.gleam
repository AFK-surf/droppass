import gleam/bit_array
import gleam/otp/actor
import gleam/otp/supervision
import gleam/result
import redis_resp

pub type Bus {
  Local
  Redis
}

// Bound both outgoing publications and incoming WebSocket notifications.
// Blobs and approval state live in object storage, never in Pub/Sub.
const max_event_bytes = 4096

pub fn parse(endpoint: String) -> Result(redis_resp.Config, String) {
  redis_resp.parse_url(endpoint)
  |> result.replace_error("invalid DROPPASS_REDIS_URL")
}

pub fn redis_supervised(
  config: redis_resp.Config,
) -> supervision.ChildSpecification(redis_resp.Client) {
  supervision.worker(fn() {
    use client <- result.try(
      redis_resp.start(config)
      |> result.map_error(actor.InitFailed),
    )
    case register_redis(client) {
      Ok(started) -> Ok(started)
      Error(AlreadyStarted) ->
        Error(actor.InitFailed("Redis client already registered"))
    }
  })
}

pub fn publish(bus: Bus, channel: String, payload: String) -> Nil {
  let bytes = bit_array.from_string(payload)
  case bit_array.byte_size(bytes) <= max_event_bytes, bus {
    False, _ -> Nil
    True, Local -> publish_local(channel, payload)
    True, Redis ->
      redis_resp.cast_command(redis_client(), [
        <<"PUBLISH":utf8>>,
        bit_array.from_string(channel),
        bytes,
      ])
  }
}

pub fn unsubscribe(bus: Bus, channel: String) -> Nil {
  case bus {
    Local -> unsubscribe_local(channel)
    Redis ->
      redis_resp.unsubscribe(redis_client(), bit_array.from_string(channel))
  }
}

pub fn subscribe(
  bus: Bus,
  channel: String,
  handler: fn(String) -> Nil,
) -> Result(Nil, String) {
  case bus {
    Local -> subscribe_local(channel, handler)
    Redis ->
      redis_resp.subscribe_events(
        redis_client(),
        bit_array.from_string(channel),
        fn(event) {
          case event {
            // Pub/Sub has no replay. Close the WebSocket so it resyncs from S3.
            redis_resp.Disconnected -> handler("disconnect")
            redis_resp.Resubscribed -> Nil
            redis_resp.Message(bytes) -> deliver(bytes, handler)
          }
        },
      )
  }
}

fn deliver(bytes: BitArray, handler: fn(String) -> Nil) -> Nil {
  case bit_array.byte_size(bytes) <= max_event_bytes {
    False -> Nil
    True ->
      case bit_array.to_string(bytes) {
        Ok(payload) -> handler(payload)
        Error(_) -> Nil
      }
  }
}

type RegistrationError {
  AlreadyStarted
}

@external(erlang, "droppass_bus_ffi", "register_redis")
fn register_redis(
  client: redis_resp.Client,
) -> Result(actor.Started(redis_resp.Client), RegistrationError)

@external(erlang, "droppass_bus_ffi", "redis_client")
fn redis_client() -> redis_resp.Client

@external(erlang, "droppass_bus_ffi", "start")
pub fn start_local() -> Result(Nil, String)

@external(erlang, "droppass_bus_ffi", "publish")
fn publish_local(channel: String, payload: String) -> Nil

@external(erlang, "droppass_bus_ffi", "subscribe")
fn subscribe_local(
  channel: String,
  handler: fn(String) -> Nil,
) -> Result(Nil, String)

@external(erlang, "droppass_bus_ffi", "unsubscribe")
fn unsubscribe_local(channel: String) -> Nil
