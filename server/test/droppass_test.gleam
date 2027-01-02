import droppass/sync_events
import droppass/web_http
import gleam/bit_array
import gleam/bytes_tree
import gleam/dynamic
import gleam/erlang/process
import gleam/http/response
import gleam/list
import gleam/option.{Some}
import gleam/otp/actor
import gleam/string
import mist
import open_loop/storage/port
import open_loop/storage/s3
import redis_resp
import v4_leases_test
import v4_test

pub fn main() {
  web_http_tests()
  redis_notifications()
  s3_listing()
  v4_leases_test.run()
  v4_test.run()
}

fn web_http_tests() {
  // Custom & local issuer sanitization + dynamic CSP.
  let assert "https://id.example.com" =
    web_http.sanitize_issuer("https://id.example.com/")
  let assert "http://127.0.0.1:9000" =
    web_http.sanitize_issuer("http://127.0.0.1:9000/")
  let assert "https://auth.afk.surf" =
    web_http.sanitize_issuer("https://evil.example; script-src *")
  let assert "https://auth.afk.surf" = web_http.sanitize_issuer("")
  let csp = web_http.content_security_policy("http://127.0.0.1:9000")
  let assert True =
    string.contains(csp, "connect-src 'self' http://127.0.0.1:9000;")
  let assert True = string.contains(csp, "base-uri 'none'")

  // Serve index.html on /auth/callback with root-absolute assets & meta issuer,
  // HEAD returns 200 with empty body, and host_webgpu.js is allowlisted.
  let dir = "/tmp/droppass-web-http-test-" <> random_hex()
  let assert "Ok" = string.inspect(write_test_dir(dir))
  let assert "Ok" =
    string.inspect(write_test_file(
      dir <> "/index.html",
      "<html><head><title>D</title></head><body><script type=\"module\" src=\"./boot.mjs\"></script><link href=\"./style.css\"></body></html>",
    ))
  let assert "Ok" =
    string.inspect(write_test_file(
      dir <> "/host_webgpu.js",
      "export const gpu = true;",
    ))

  let assert Some(cb_resp) =
    web_http.serve(
      dir,
      ["auth", "callback"],
      "",
      "http://127.0.0.1:9000",
      False,
    )
  let assert 200 = cb_resp.status
  let assert Ok(
    "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; connect-src 'self' http://127.0.0.1:9000; worker-src 'self'; style-src 'self' 'unsafe-inline'; font-src 'self'; img-src 'self' data:; base-uri 'none'; frame-ancestors 'none'; form-action 'self'",
  ) = response.get_header(cb_resp, "content-security-policy")
  let assert mist.Bytes(cb_tree) = cb_resp.body
  let assert Ok(cb_html) = bit_array.to_string(bytes_tree.to_bit_array(cb_tree))
  let assert True = string.contains(cb_html, "src=\"/boot.mjs\"")
  let assert True = string.contains(cb_html, "href=\"/style.css\"")
  let assert True =
    string.contains(
      cb_html,
      "<meta name=\"droppass-afk-id-issuer\" content=\"http://127.0.0.1:9000\">",
    )
  let assert False = string.contains(cb_html, "<base ")

  let assert Some(head_resp) =
    web_http.serve(dir, [], "", "http://127.0.0.1:9000", True)
  let assert 200 = head_resp.status
  let assert mist.Bytes(head_tree) = head_resp.body
  let assert 0 = bit_array.byte_size(bytes_tree.to_bit_array(head_tree))

  let assert Some(gpu_resp) =
    web_http.serve(dir, ["host_webgpu.js"], "", "https://auth.afk.surf", False)
  let assert 200 = gpu_resp.status
  let assert Ok("text/javascript; charset=utf-8") =
    response.get_header(gpu_resp, "content-type")

  let _ = remove_test_dir(dir)
  Nil
}

@external(erlang, "file", "make_dir")
fn write_test_dir(path: String) -> dynamic.Dynamic

@external(erlang, "file", "write_file")
fn write_test_file(path: String, data: String) -> dynamic.Dynamic

@external(erlang, "file", "del_dir_r")
fn remove_test_dir(path: String) -> dynamic.Dynamic

@external(erlang, "crypto", "strong_rand_bytes")
fn strong_rand_bytes(n: Int) -> BitArray

fn random_hex() -> String {
  bit_array.base16_encode(strong_rand_bytes(8))
}

fn s3_listing() {
  let start = "<ListBucketResult>"
  let end = "</ListBucketResult>"
  let more = "<IsTruncated>true</IsTruncated>"
  let last = "<IsTruncated>false</IsTruncated>"
  let assert Ok(#(page, True)) =
    s3.parse_list(
      start
      <> more
      <> "<EncodingType>url</EncodingType>"
      <> "<CommonPrefixes><Prefix>a%2Fb%2F</Prefix></CommonPrefixes>"
      <> "<NextContinuationToken>a&amp;b</NextContinuationToken>"
      <> end,
    )
  let assert ["a%2Fb%2F"] = page.prefixes
  let assert Some("a&b") = page.next_token
  let assert Ok(#(_, False)) = s3.parse_list(start <> last <> end)
  let deep_open = string.repeat("<x>", 65)
  let deep_close = string.repeat("</x>", 65)
  list.each(
    [
      start <> end,
      start <> last,
      start <> more <> end,
      start <> "<IsTruncated>unknown</IsTruncated>" <> end,
      start <> last <> "<CommonPrefixes></CommonPrefixes>" <> end,
      start <> last <> "<Contents><Key>k</Key><Size>1</Size>" <> end,
      start
        <> last
        <> "<Contents><Key>secret-key</Key><Size>1</Size><LastModified>not-a-date</LastModified></Contents>"
        <> end,
      start <> last <> deep_open <> deep_close <> end,
    ],
    fn(xml) {
      let assert Error(port.IoError(msg)) = s3.parse_list(xml)
      let assert False = string.contains(msg, "secret-key")
      Nil
    },
  )
  let assert Error(port.IoError("invalid S3 object timestamp")) =
    s3.parse_list(
      start
      <> last
      <> "<Contents><Key>secret-key</Key><Size>1</Size><LastModified>not-a-date</LastModified></Contents>"
      <> end,
    )
  Nil
}

@external(erlang, "droppass_redis_test_ffi", "with_broker")
fn with_broker(conflict: fn(String) -> Nil, subscribe: fn(String) -> Nil) -> Nil

fn redis_notifications() {
  use url <- with_broker(fn(url) {
    let assert Ok(config) = sync_events.parse(url)
    let assert Error(actor.InitFailed("Redis client already registered")) =
      sync_events.redis_supervised(config).start()
    Nil
  })
  let assert Ok(config) = sync_events.parse(url)
  let assert Ok(started) = sync_events.redis_supervised(config).start()
  let events = process.new_subject()
  let assert Ok(Nil) =
    sync_events.subscribe(sync_events.Redis, "events", fn(text) {
      process.send(events, text)
    })
  let assert Ok("before") = process.receive(events, 5000)
  let assert Ok("disconnect") = process.receive(events, 5000)
  let assert Ok("after") = process.receive(events, 5000)
  redis_resp.stop(started.data)
}
