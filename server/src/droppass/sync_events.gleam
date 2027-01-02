import gleam/option.{type Option}
import gleam/otp/actor
import gleam/otp/supervision
import gleam/result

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

@external(erlang, "droppass_bus_ffi", "subscribe")
fn subscribe_local(
  vault: String,
  handler: fn(String) -> Nil,
) -> Result(Nil, String)

@external(erlang, "open_loop_redis_ffi", "parse_url")
fn parse_redis(url: String) -> Result(RedisConfig, String)

@external(erlang, "open_loop_redis_ffi", "start")
fn start_redis(
  config: RedisConfig,
  named: Bool,
) -> Result(actor.Started(RedisClient), String)

@external(erlang, "open_loop_redis_ffi", "named")
fn redis_client() -> RedisClient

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
