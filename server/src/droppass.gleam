import droppass/json_http
import droppass/sync_events
import droppass/v4_afk_auth
import droppass/v4_events_dialer
import droppass/v4_http
import droppass/v4_leases
import droppass/web_http
import envoy
import gleam/json
import utc_time

import gleam/bytes_tree
import gleam/dict
import gleam/erlang/process
import gleam/http.{Get, Head}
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
  use _ <- result.try(case result.is_ok(v4_afk_auth.mldsa87_generate_key()) {
    True -> Ok(Nil)
    False ->
      Error("OTP crypto does not support mldsa87 (OpenSSL >= 3.5 required)")
  })
  use storage <- result.try(case envoy.get("DROPPASS_STORAGE") {
    Ok("s3://" <> spec) -> s3.from_env(spec)
    _ -> Error("DROPPASS_STORAGE must be s3://bucket[/prefix]")
  })
  let bind = envoy.get("DROPPASS_BIND") |> result.unwrap("127.0.0.1")
  use port_number <- result.try(
    case envoy.get("DROPPASS_PORT") |> result.unwrap("8080") |> int.parse {
      Ok(value) if value > 0 && value <= 65_535 -> Ok(value)
      _ -> Error("invalid DROPPASS_PORT")
    },
  )
  let root = supervisor.new(supervisor.RestForOne)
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
  let afk_id_issuer =
    envoy.get("DROPPASS_AFK_ID_ISSUER")
    |> result.unwrap("https://auth.afk.surf")
    |> web_http.sanitize_issuer
  let v4_auth = case envoy.get("DROPPASS_AFK_ID_JWKS") {
    Error(_) | Ok("") ->
      Ok(v4_afk_auth.AuthConfig(
        issuer: afk_id_issuer,
        audience: envoy.get("DROPPASS_AFK_ID_AUDIENCE")
          |> result.unwrap("https://sync.droppass.ai"),
        jwks: dict.new(),
      ))
    Ok(raw) ->
      case v4_afk_auth.parse_jwks(raw) {
        Ok(jwks) ->
          Ok(v4_afk_auth.AuthConfig(
            issuer: afk_id_issuer,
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
  let root =
    supervisor.add(
      root,
      v4_leases.sweeper_supervised(storage, utc_time.now_seconds),
    )
  let web_root = envoy.get("DROPPASS_WEB_ROOT") |> result.unwrap("")
  let handler = fn(req: request.Request(mist.Connection)) {
    case req.method, request.path_segments(req) {
      _, ["v4", ..rest] -> v4_http.handle(req, storage, bus, v4_auth, rest)
      Get, ["healthz"] ->
        json_http.reply(200, json.object([#("ok", json.bool(True))]))
      Head, ["healthz"] ->
        response.new(200)
        |> response.set_header(
          "content-type",
          "application/json; charset=utf-8",
        )
        |> response.set_body(mist.Bytes(bytes_tree.new()))
      Get, path if web_root != "" ->
        case
          web_http.serve(
            web_root,
            path,
            request.get_header(req, "if-none-match") |> result.unwrap(""),
            afk_id_issuer,
            False,
          )
        {
          Some(page) -> page
          None -> json_http.error(404, "not_found")
        }
      Head, path if web_root != "" ->
        case
          web_http.serve(
            web_root,
            path,
            request.get_header(req, "if-none-match") |> result.unwrap(""),
            afk_id_issuer,
            True,
          )
        {
          Some(page) -> page
          None -> json_http.error(404, "not_found")
        }
      _, _ -> json_http.error(404, "not_found")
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

@external(erlang, "erlang", "halt")
fn halt(status: Int) -> Nil
