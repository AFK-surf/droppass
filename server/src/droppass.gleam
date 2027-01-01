import droppass/blob_http
import droppass/lease_http
import droppass/remote_relay
import droppass/sync_events
import droppass/sync_http
import droppass/sync_store
import droppass/sync_compaction
import droppass/v4_afk_auth
import droppass/v4_events_dialer
import droppass/v4_http
import droppass/web_http
import envoy
import gleam/bytes_tree
import gleam/dict
import gleam/erlang/process
import gleam/http.{Get}
import gleam/http/request
import gleam/http/response
import gleam/int
import gleam/io
import gleam/option.{None, Some}
import gleam/otp/static_supervisor as supervisor
import gleam/result
import mist
import open_loop/storage/s3

pub fn main() -> Nil {
  case init() {
    Ok(_) -> process.sleep_forever()
    Error(error) -> {
      io.println_error("droppass-server: " <> error)
      halt(1)
    }
  }
}

fn init() -> Result(Nil, String) {
  use _ <- result.try(case remote_relay.mldsa87_supported() {
    True -> Ok(Nil)
    False ->
      Error("OTP crypto does not support mldsa87 (OpenSSL >= 3.5 required)")
  })
  use storage <- result.try(case envoy.get("DROPPASS_STORAGE") {
    Ok("s3://" <> spec) -> s3.from_env(spec)
    _ -> Error("DROPPASS_STORAGE must be s3://bucket[/prefix]")
  })
  use grace <- result.try(case envoy.get("DROPPASS_BLOB_RECLAIM_GRACE_SECONDS") {
    Error(_) -> Ok(sync_store.blob_reclaim_grace_seconds)
    Ok(raw) -> case int.parse(raw) {
      Ok(seconds) if seconds >= 0 -> Ok(seconds)
      _ -> Error("invalid DROPPASS_BLOB_RECLAIM_GRACE_SECONDS")
    }
  })
  let bind = envoy.get("DROPPASS_BIND") |> result.unwrap("127.0.0.1")
  use port_number <- result.try(
    case envoy.get("DROPPASS_PORT") |> result.unwrap("8080") |> int.parse {
      Ok(value) if value > 0 && value <= 65_535 -> Ok(value)
      _ -> Error("invalid DROPPASS_PORT")
    },
  )
  let root =
    supervisor.new(supervisor.RestForOne)
    |> supervisor.add(sync_compaction.supervised())
  use #(root, bus) <- result.try(case envoy.get("DROPPASS_REDIS_URL") {
    Error(_) | Ok("") ->
      sync_events.start_local()
      |> result.map(fn(_) { #(root, sync_events.Local) })
    Ok(url) -> {
      use config <- result.map(sync_events.parse(url))
      #(
        supervisor.add(root, sync_events.redis_supervised(config)),
        sync_events.Redis,
      )
    }
  })
  // Isolate `/v1/` from malformed `/v4/` AFK ID JWKS configuration:
  // log and degrade `/v4/auth/afk-id` to 503 instead of aborting server startup.
  let v4_auth = case envoy.get("DROPPASS_AFK_ID_JWKS") {
    Error(_) | Ok("") ->
      Ok(v4_afk_auth.AuthConfig(
        issuer: envoy.get("DROPPASS_AFK_ID_ISSUER")
          |> result.unwrap("https://auth.afk.surf"),
        audience: envoy.get("DROPPASS_AFK_ID_AUDIENCE")
          |> result.unwrap("https://sync.droppass.ai"),
        jwks: dict.new(),
      ))
    Ok(raw) ->
      case v4_afk_auth.parse_jwks(raw) {
        Ok(jwks) ->
          Ok(v4_afk_auth.AuthConfig(
            issuer: envoy.get("DROPPASS_AFK_ID_ISSUER")
              |> result.unwrap("https://auth.afk.surf"),
            audience: envoy.get("DROPPASS_AFK_ID_AUDIENCE")
              |> result.unwrap("https://sync.droppass.ai"),
            jwks:,
          ))
        Error(reason) -> {
          io.println_error(
            "droppass-server: disabling /v4 auth due to invalid DROPPASS_AFK_ID_JWKS: "
            <> reason,
          )
          Error(reason)
        }
      }
  }
  let root = case envoy.get("DROPPASS_AFK_ID_EVENTS_URL") {
    Ok(url) if url != "" -> {
      let token = envoy.get("DROPPASS_AFK_ID_EVENTS_TOKEN") |> result.unwrap("")
      supervisor.add(
        root,
        v4_events_dialer.supervised(
          storage,
          bus,
          v4_events_dialer.DialerConfig(url, token),
        ),
      )
    }
    _ -> root
  }
  let http = fn(req) {
    case request.path_segments(req) {
      ["v1", "vaults", vault, "agents", action] ->
        remote_relay.handle_agents(req, storage, vault, action, bus)
      ["v1", "vaults", vault, "approvals", id, action] ->
        remote_relay.handle(req, storage, vault, id, action, bus)
      ["v1", "vaults", vault, "leases", lease] ->
        lease_http.handle(req, storage, vault, lease, None)
      ["v1", "vaults", vault, "leases", lease, action] ->
        lease_http.handle(req, storage, vault, lease, Some(action))
      _ -> sync_http.handle(req, storage, grace, fn(vault, generation, head, due) {
        sync_events.publish(bus, vault, generation, head)
        case due {
          True -> sync_compaction.request(storage, vault, grace)
          False -> Nil
        }
      }, fn(vault, generation) { sync_events.disconnect(bus, vault, generation) })
    }
  }
  let web_root = envoy.get("DROPPASS_WEB_ROOT") |> result.unwrap("")
  let handler = fn(req: request.Request(mist.Connection)) {
    case req.method, request.path_segments(req) {
      _, ["v4", ..rest] -> v4_http.handle(req, storage, bus, v4_auth, rest)
      Get, ["v1", "vaults", vault, "events"] ->
        case sync_http.valid_id(vault) {
          False -> plain_error(400, "{\"error\":\"invalid_vault_id\"}")
          True -> sync_events.websocket(req, bus, storage, vault)
        }
      _, ["v1", "vaults", vault, "blob", item, digest] -> blob_http.handle(req, storage, vault, item, digest)
      Get, path if web_root != "" ->
        case web_http.serve(web_root, path, request.get_header(req, "if-none-match") |> result.unwrap("")) {
          Some(page) -> page
          None -> http(req)
        }
      _, _ -> http(req)
    }
  }
  use _ <- result.map(
    root
    |> supervisor.add(
      mist.new(handler)
      |> mist.bind(bind)
      |> mist.port(port_number)
      |> mist.supervised,
    )
    |> supervisor.start
    |> result.replace_error("could not start sync service"),
  )
  Nil
}

fn plain_error(
  status: Int,
  body: String,
) -> response.Response(mist.ResponseData) {
  response.new(status)
  |> response.set_header("content-type", "application/json")
  |> response.set_body(mist.Bytes(bytes_tree.from_string(body)))
}

@external(erlang, "erlang", "halt")
fn halt(status: Int) -> Nil
