import crypto_kit
import gleam/bit_array
import gleam/bytes_tree
import gleam/dynamic.{type Dynamic}
import gleam/http/response
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/string
import mist

const default_afk_id_issuer = "https://auth.afk.surf"

pub fn sanitize_issuer(raw: String) -> String {
  let trimmed = string.trim(raw)
  let trimmed = case string.ends_with(trimmed, "/") {
    True -> string.drop_end(trimmed, 1)
    False -> trimmed
  }
  let valid_scheme =
    string.starts_with(trimmed, "https://")
    || string.starts_with(trimmed, "http://127.0.0.1:")
    || string.starts_with(trimmed, "http://localhost:")
  let safe_chars =
    !string.contains(trimmed, " ")
    && !string.contains(trimmed, "\t")
    && !string.contains(trimmed, "\r")
    && !string.contains(trimmed, "\n")
    && !string.contains(trimmed, ";")
    && !string.contains(trimmed, "'")
    && !string.contains(trimmed, "\"")
    && !string.contains(trimmed, "<")
    && !string.contains(trimmed, ">")
    && !string.contains(trimmed, "\\")
    && !string.contains(trimmed, ",")
    && !string.contains(trimmed, "?")
    && !string.contains(trimmed, "#")
  case valid_scheme && safe_chars {
    True -> trimmed
    False -> default_afk_id_issuer
  }
}

pub fn content_security_policy(issuer: String) -> String {
  let safe_issuer = sanitize_issuer(issuer)
  "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; connect-src 'self' "
  <> safe_issuer
  <> "; worker-src 'self'; style-src 'self' 'unsafe-inline'; font-src 'self'; img-src 'self' data:; base-uri 'none'; frame-ancestors 'none'; form-action 'self'"
}

fn rewrite_index_html(content: BitArray, issuer: String) -> BitArray {
  case bit_array.to_string(content) {
    Error(_) -> content
    Ok(html) -> {
      let safe_issuer = sanitize_issuer(issuer)
      let meta =
        "<meta name=\"droppass-afk-id-issuer\" content=\""
        <> safe_issuer
        <> "\">"
      let rooted =
        html
        |> string.replace("src=\"./", "src=\"/")
        |> string.replace("src='./", "src='/")
        |> string.replace("href=\"./", "href=\"/")
        |> string.replace("href='./", "href='/")
      let injected = case string.contains(rooted, "</head>") {
        True -> string.replace(rooted, "</head>", meta <> "</head>")
        False -> meta <> rooted
      }
      bit_array.from_string(injected)
    }
  }
}

pub fn serve(
  root: String,
  path: List(String),
  if_none_match: String,
  afk_id_issuer: String,
  head_only: Bool,
) -> Option(response.Response(mist.ResponseData)) {
  let csp = content_security_policy(afk_id_issuer)
  case asset(path) {
    None -> None
    Some(#(name, content_type)) ->
      Some(
        case read_file(root <> "/" <> name) {
          Ok(raw_content) -> {
            let content = case name {
              "index.html" -> rewrite_index_html(raw_content, afk_id_issuer)
              _ -> raw_content
            }
            let hash =
              crypto_kit.sha256(content)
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
              False -> {
                let body = case head_only {
                  True -> bytes_tree.new()
                  False -> bytes_tree.from_bit_array(content)
                }
                response.new(200)
                |> response.set_header("content-type", content_type)
                |> response.set_body(mist.Bytes(body))
              }
            }
            |> response.set_header("etag", tag)
            |> response.set_header("cache-control", "no-cache")
          }
          Error(_) -> {
            let body = case head_only {
              True -> bytes_tree.new()
              False -> bytes_tree.from_string("Not found")
            }
            response.new(404)
            |> response.set_header("content-type", "text/plain; charset=utf-8")
            |> response.set_body(mist.Bytes(body))
          }
        }
        |> response.set_header("content-security-policy", csp)
        |> response.set_header("x-content-type-options", "nosniff"),
      )
  }
}

fn asset(path: List(String)) -> Option(#(String, String)) {
  case path {
    [] | ["index.html"] | ["auth", "callback"] ->
      Some(#("index.html", "text/html; charset=utf-8"))
    ["host.js"] -> Some(#("host.js", "text/javascript; charset=utf-8"))
    ["host_webgpu.js"] ->
      Some(#("host_webgpu.js", "text/javascript; charset=utf-8"))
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
