import gleam/bit_array
import gleam/bytes_tree
import gleam/crypto
import gleam/dynamic.{type Dynamic}
import gleam/http/response
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/string
import mist

const content_security_policy =
  "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; connect-src 'self' https://auth.afk.surf; worker-src 'self'; style-src 'self' 'unsafe-inline'; font-src 'self'; img-src 'self' data:; base-uri 'none'; frame-ancestors 'none'; form-action 'self'"

pub fn serve(
  root: String,
  path: List(String),
  if_none_match: String,
) -> Option(response.Response(mist.ResponseData)) {
  case asset(path) {
    None -> None
    Some(#(name, content_type)) ->
      Some(
        case read_file(root <> "/" <> name) {
          Ok(content) -> {
            let hash =
              crypto.hash(crypto.Sha256, content)
              |> bit_array.base16_encode
              |> string.slice(0, 32)
            let tag = "\"" <> hash <> "\""
            let matches =
              string.split(if_none_match, ",")
              |> list.any(fn(value) {
                let token = string.trim(value)
                token == "*" || token == tag || token == "W/" <> tag
              })
            case matches {
              True ->
                response.new(304)
                |> response.set_body(mist.Bytes(bytes_tree.new()))
              False ->
                response.new(200)
                |> response.set_header("content-type", content_type)
                |> response.set_body(
                  mist.Bytes(bytes_tree.from_bit_array(content)),
                )
            }
            |> response.set_header("etag", tag)
            |> response.set_header("cache-control", "no-cache")
          }
          Error(_) ->
            response.new(404)
            |> response.set_header("content-type", "text/plain; charset=utf-8")
            |> response.set_body(
              mist.Bytes(bytes_tree.from_string("Not found")),
            )
        }
        |> response.set_header(
          "content-security-policy",
          content_security_policy,
        )
        |> response.set_header("x-content-type-options", "nosniff"),
      )
  }
}

fn asset(path: List(String)) -> Option(#(String, String)) {
  case path {
    [] | ["index.html"] | ["auth", "callback"] ->
      Some(#("index.html", "text/html; charset=utf-8"))
    ["host.js"] -> Some(#("host.js", "text/javascript; charset=utf-8"))
    ["boot.mjs"] -> Some(#("boot.mjs", "text/javascript; charset=utf-8"))
    ["browser-host.mjs"] ->
      Some(#("browser-host.mjs", "text/javascript; charset=utf-8"))
    ["pion_host_bridge.mjs"] ->
      Some(#("pion_host_bridge.mjs", "text/javascript; charset=utf-8"))
    ["pion_wasm_rt_web.min.mjs"] ->
      Some(#("pion_wasm_rt_web.min.mjs", "text/javascript; charset=utf-8"))
    ["vault-worker.mjs"] ->
      Some(#("vault-worker.mjs", "text/javascript; charset=utf-8"))
    ["vault-sync.mjs"] ->
      Some(#("vault-sync.mjs", "text/javascript; charset=utf-8"))
    ["encrypted-store.mjs"] ->
      Some(#("encrypted-store.mjs", "text/javascript; charset=utf-8"))
    ["droppass_web_crypto.wasm"] ->
      Some(#("droppass_web_crypto.wasm", "application/wasm"))
    ["inter.woff2"] -> Some(#("inter.woff2", "font/woff2"))
    ["droppass_web.wasm"] -> Some(#("droppass_web.wasm", "application/wasm"))
    _ -> None
  }
}

@external(erlang, "file", "read_file")
fn read_file(path: String) -> Result(BitArray, Dynamic)
