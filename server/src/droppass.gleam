import droppass/blob_http
import droppass/remote_relay
import droppass/sync_events
import droppass/sync_http
import droppass/sync_compaction
import envoy
import gleam/bit_array
import gleam/bytes_tree
import gleam/crypto
import gleam/erlang/process
import gleam/http.{Get}
import gleam/http/request
import gleam/http/response
import gleam/int
import gleam/io
import gleam/otp/static_supervisor as supervisor
import gleam/result
import mist
import open_loop/storage/s3
import wisp
import wisp/wisp_mist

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
  wisp.configure_logger()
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
  let root =
    supervisor.new(supervisor.RestForOne)
    |> supervisor.add(sync_compaction.supervised())
  use #(root, bus) <- result.try(case envoy.get("DROPPASS_REDIS_URL") {
    Error(_) | Ok("") ->
      Ok(#(
        supervisor.add(root, sync_events.local_supervised()),
        sync_events.Local,
      ))
    Ok(url) -> {
      use config <- result.map(sync_events.parse(url))
      #(
        supervisor.add(root, sync_events.redis_supervised(config)),
        sync_events.Redis,
      )
    }
  })
  let secret =
    crypto.strong_random_bytes(48) |> bit_array.base64_url_encode(False)
  let http =
    wisp_mist.handler(
      fn(req) {
        case wisp.path_segments(req) {
          ["v1", "vaults", vault, "approvals", id, action] ->
            remote_relay.handle(req, storage, vault, id, action, sync_events.publish_approval)
          _ -> sync_http.handle(req, storage, fn(vault, head, due) {
            sync_events.publish(bus, vault, head)
            case due {
              True -> sync_compaction.request(storage, vault)
              False -> Nil
            }
          })
        }
      },
      secret,
    )
  let handler = fn(req: request.Request(mist.Connection)) {
    case req.method, request.path_segments(req) {
      Get, ["v1", "vaults", vault, "events"] -> {
        case sync_http.valid_id(vault) {
          False -> plain_error(400, "{\"error\":\"invalid_vault_id\"}")
          True ->
            case sync_http.authorize(req, storage, vault) {
              Ok(_) -> sync_events.websocket(req, bus, storage, vault)
              Error(rejection) ->
                plain_error(
                  rejection.status,
                  "{\"error\":\"websocket_unavailable\"}",
                )
            }
        }
      }
      _, ["v1", "vaults", vault, "blob", item, digest] -> blob_http.handle(req, storage, vault, item, digest)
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
