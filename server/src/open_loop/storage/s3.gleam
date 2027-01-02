//// S3-compatible storage for JSON records, using signed OTP HTTP requests.

import crypto_kit
import envoy
import gleam/bit_array
import gleam/int
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import gleam/uri
import open_loop/storage/port.{
  type Storage, type StorageError, Entry, StoredObject,
}
import s3_sigv4.{type Credentials, Credentials, Request}
import s3_xml
import utc_time

pub type Config {
  Config(
    endpoint: String,
    region: String,
    bucket: String,
    prefix: String,
    path_style: Bool,
    credentials: Credentials,
  )
}

pub fn from_env(spec: String) -> Result(Storage, String) {
  let #(bucket, prefix) = case string.split_once(spec, "/") {
    Ok(parts) -> parts
    Error(_) -> #(spec, "")
  }
  use _ <- result.try(case valid_bucket(bucket) {
    True -> Ok(Nil)
    False -> Error("invalid storage bucket name")
  })
  use _ <- result.try(case prefix {
    "" -> Ok(Nil)
    _ -> port.validate(prefix) |> result.replace_error("invalid storage prefix")
  })
  let custom_endpoint =
    env(["DROPPASS_S3_ENDPOINT", "AWS_ENDPOINT_URL_S3", "AWS_ENDPOINT_URL"])
  let region =
    env(["DROPPASS_S3_REGION", "AWS_REGION", "AWS_DEFAULT_REGION"])
    |> option.unwrap(case custom_endpoint {
      Some(_) -> "auto"
      None -> "us-east-1"
    })
  let endpoint =
    option.unwrap(custom_endpoint, "https://s3." <> region <> ".amazonaws.com")
  let default_path_style =
    option.is_some(custom_endpoint) || string.contains(bucket, ".")
  use path_style <- result.try(
    case env(["DROPPASS_S3_PATH_STYLE"]) |> option.map(string.lowercase) {
      None -> Ok(default_path_style)
      Some("true") | Some("1") -> Ok(True)
      Some("false") | Some("0") -> Ok(False)
      _ -> Error("invalid DROPPASS_S3_PATH_STYLE (use true or false)")
    },
  )
  use access_key_id <- result.try(
    env(["DROPPASS_S3_ACCESS_KEY_ID", "AWS_ACCESS_KEY_ID"])
    |> option.to_result("missing S3 access key ID"),
  )
  use secret_access_key <- result.try(
    env(["DROPPASS_S3_SECRET_ACCESS_KEY", "AWS_SECRET_ACCESS_KEY"])
    |> option.to_result("missing S3 secret access key"),
  )
  let session_token = env(["DROPPASS_S3_SESSION_TOKEN", "AWS_SESSION_TOKEN"])
  new(Config(
    endpoint:,
    region:,
    bucket:,
    prefix:,
    path_style:,
    credentials: Credentials(access_key_id:, secret_access_key:, session_token:),
  ))
}

fn env(names: List(String)) -> Option(String) {
  list.find_map(names, fn(name) {
    case envoy.get(name) {
      Ok(value) if value != "" -> Ok(value)
      _ -> Error(Nil)
    }
  })
  |> option.from_result
}

fn valid_bucket(bucket: String) -> Bool {
  bucket != ""
  && list.all(string.to_utf_codepoints(bucket), fn(cp) {
    let n = string.utf_codepoint_to_int(cp)
    n >= 97 && n <= 122 || n >= 48 && n <= 57 || n == 45 || n == 46
  })
}

type Client {
  Client(
    origin: String,
    authority: String,
    bucket_path: String,
    prefix: String,
    region: String,
    credentials: Credentials,
  )
}

pub fn new(config: Config) -> Result(Storage, String) {
  use endpoint <- result.try(
    uri.parse(config.endpoint) |> result.replace_error("invalid S3 endpoint"),
  )
  use #(scheme, host) <- result.try(
    case
      endpoint.scheme,
      endpoint.host,
      endpoint.userinfo,
      endpoint.query,
      endpoint.fragment,
      endpoint.path
    {
      Some(scheme), Some(host), None, None, None, path
        if host != ""
        && { scheme == "http" || scheme == "https" }
        && { path == "" || path == "/" }
      -> Ok(#(scheme, string.lowercase(host)))
      _, _, _, _, _, _ -> Error("S3 endpoint must be an HTTP(S) origin")
    },
  )
  let host = case config.path_style {
    True -> host
    False -> config.bucket <> "." <> host
  }
  let authority = case scheme, endpoint.port {
    "http", Some(80) | "https", Some(443) | _, None -> host
    _, Some(port) -> host <> ":" <> int.to_string(port)
  }
  let bucket_path = case config.path_style {
    True -> "/" <> config.bucket
    False -> ""
  }
  let client =
    Client(
      origin: scheme <> "://" <> authority,
      authority:,
      bucket_path:,
      prefix: config.prefix,
      region: config.region,
      credentials: config.credentials,
    )
  Ok(port.new(
    mode: "s3",
    list: fn(path) { list_directory(client, path) },
    read: fn(path) {
      use response <- result.try(
        send(client, Get, Some(key(client, path)), [], [], <<>>),
      )
      use etag <- result.map(etag(response))
      StoredObject(bytes: response.body, etag:)
    },
    write: fn(path, condition, bytes) {
      let conditions = case condition {
        port.Match(etag) -> [#("if-match", etag)]
        port.Absent -> [#("if-none-match", "*")]
      }
      put(client, path, conditions, bytes)
    },
    delete: fn(path) {
      let object = Some(key(client, path))
      // DeleteObject is idempotent and by itself reports success for missing keys.
      send(client, Delete, object, [], [], <<>>) |> result.map(fn(_) { Nil })
    },
    stat: fn(path) {
      send(client, Head, Some(key(client, path)), [], [], <<>>)
      |> result.replace(Nil)
    },
    upload: fn(path, length, digest, read) {
      upload_blob(client, path, length, digest, read)
    },
    download: fn(path) { download_blob(client, path) },
    test_connection: fn() {
      let prefix = case client.prefix {
        "" -> ""
        prefix -> prefix <> "/"
      }
      use _ <- result.map(
        list_page(client, [#("prefix", prefix), #("max-keys", "1")]),
      )
      "s3"
    },
  ))
}

fn key(client: Client, path: String) -> String {
  case client.prefix {
    "" -> path
    prefix -> prefix <> "/" <> path
  }
}

fn put(
  client: Client,
  path: String,
  conditions: List(#(String, String)),
  bytes: BitArray,
) -> Result(String, StorageError) {
  use response <- result.try(send(
    client,
    Put,
    Some(key(client, path)),
    [],
    conditions,
    bytes,
  ))
  etag(response)
}

fn etag(response: Response) -> Result(String, StorageError) {
  case list.key_find(response.headers, "etag") {
    Ok(value) if value != "" -> Ok(value)
    _ -> Error(port.IoError("S3 response has no ETag"))
  }
}

fn list_directory(
  client: Client,
  path: String,
) -> Result(List(port.Entry), StorageError) {
  use _ <- result.try(port.validate(path))
  let prefix = key(client, path) <> "/"
  let query = [
    #("prefix", prefix),
    #("delimiter", "/"),
    #("encoding-type", "url"),
  ]
  use entries <- result.map(list_all(client, query, prefix, path, None, [], []))
  list.sort(entries, fn(a, b) { string.compare(a.path, b.path) })
}

fn list_all(
  client: Client,
  query: List(#(String, String)),
  prefix: String,
  path: String,
  token: Option(String),
  seen: List(String),
  entries: List(port.Entry),
) -> Result(List(port.Entry), StorageError) {
  let page_query = case token {
    None -> query
    Some(token) -> [#("continuation-token", token), ..query]
  }
  use #(page, url_encoded) <- result.try(list_page(client, page_query))
  let files =
    list.filter_map(page.contents, fn(object) {
      use child <- result.map(child_name(object.key, prefix, False, url_encoded))
      Entry(
        path: path <> "/" <> child,
        is_dir: False,
        size: object.size,
        etag: object.etag,
      )
    })
  let directories =
    list.filter_map(page.prefixes, fn(raw) {
      use child <- result.map(child_name(raw, prefix, True, url_encoded))
      Entry(path: path <> "/" <> child, is_dir: True, size: 0, etag: None)
    })
  let entries = list.append(files, list.append(directories, entries))
  case page.is_truncated, page.next_token {
    False, _ -> Ok(entries)
    True, None -> Error(port.IoError("missing S3 continuation token"))
    True, Some(next) ->
      case list.contains(seen, next) {
        True -> Error(port.IoError("repeated S3 continuation token"))
        False ->
          list_all(
            client,
            query,
            prefix,
            path,
            Some(next),
            [next, ..seen],
            entries,
          )
      }
  }
}

fn child_name(
  raw: String,
  prefix: String,
  directory: Bool,
  encoded: Bool,
) -> Result(String, Nil) {
  use key <- result.try(case encoded {
    True -> string.replace(raw, "+", "%20") |> uri.percent_decode
    False -> Ok(raw)
  })
  use _ <- result.try(case string.starts_with(key, prefix) {
    True -> Ok(Nil)
    False -> Error(Nil)
  })
  let name = string.remove_prefix(key, prefix)
  let name = case directory {
    True -> string.drop_end(name, 1)
    False -> name
  }
  case
    !string.contains(name, "/")
    && !port.temporary(name)
    && port.validate(name) == Ok(Nil)
  {
    True -> Ok(name)
    False -> Error(Nil)
  }
}

fn list_page(
  client: Client,
  query: List(#(String, String)),
) -> Result(#(s3_xml.ListPage, Bool), StorageError) {
  use response <- result.try(
    send(client, Get, None, [#("list-type", "2"), ..query], [], <<>>),
  )
  use xml <- result.try(
    bit_array.to_string(response.body)
    |> result.replace_error(port.IoError("non-UTF-8 S3 list response")),
  )
  parse_list(xml)
}

// Never treat an incomplete listing as the last page. The shared decoder
// defaults absent pagination state to false and skips missing prefixes.
pub fn parse_list(
  xml: String,
) -> Result(#(s3_xml.ListPage, Bool), StorageError) {
  use _ <- result.try(
    case
      string.contains(xml, "<ListBucketResult")
      && string.contains(xml, "</ListBucketResult>")
    {
      True -> Ok(Nil)
      False -> Error(port.IoError("invalid S3 list response"))
    },
  )
  use _ <- result.try(case s3_xml.first_tag(xml, "IsTruncated") {
    Ok("true") | Ok("false") -> Ok(Nil)
    _ -> Error(port.IoError("missing S3 pagination state"))
  })
  use page <- result.try(
    s3_xml.parse_list_v2(xml)
    |> result.map_error(fn(reason) {
      // Never expose object keys or response excerpts in error messages.
      case reason {
        "ListObjectsV2: IsTruncated=true without NextContinuationToken" ->
          port.IoError("missing S3 continuation token")
        "ListObjectsV2: invalid <Size>" <> _ ->
          port.IoError("invalid S3 object size")
        "missing <Key>" -> port.IoError("missing S3 XML field Key")
        _ -> port.IoError("invalid S3 list response")
      }
    }),
  )
  case
    list.length(page.prefixes)
    == list.length(string.split(xml, "<CommonPrefixes>")) - 1
  {
    False -> Error(port.IoError("missing S3 XML field Prefix"))
    True -> Ok(#(page, s3_xml.first_tag(xml, "EncodingType") == Ok("url")))
  }
}

type Method {
  Get
  Head
  Put
  Delete
}

type Response {
  Response(status: Int, headers: List(#(String, String)), body: BitArray)
}

const connect_timeout_ms = 10_000

const request_timeout_ms = 15_000

fn send(
  client: Client,
  method: Method,
  object: Option(String),
  query: List(#(String, String)),
  conditions: List(#(String, String)),
  body: BitArray,
) -> Result(Response, StorageError) {
  let path = case object, client.bucket_path {
    Some(key), base -> base <> "/" <> key
    None, "" -> "/"
    None, base -> base
  }
  let url =
    client.origin
    <> s3_sigv4.encode_path(path)
    <> case query {
      [] -> ""
      _ -> "?" <> s3_sigv4.canonical_query(query)
    }
  let method_name = case method {
    Get -> "GET"
    Head -> "HEAD"
    Put -> "PUT"
    Delete -> "DELETE"
  }
  let request =
    Request(
      method: method_name,
      host: client.authority,
      path:,
      query:,
      headers: conditions,
      payload_hash: crypto_kit.sha256_hex(body),
    )
  let conditional_write = method == Put && conditions != []
  let headers =
    s3_sigv4.sign(
      request,
      client.credentials,
      client.region,
      utc_time.amz_date_now(),
    )
  use #(status, headers, body) <- result.try(
    http_request(
      method,
      url,
      headers,
      body,
      connect_timeout_ms,
      request_timeout_ms,
    )
    |> result.map_error(fn(_) {
      case conditional_write {
        True -> port.OutcomeUnknown("S3 conditional write outcome unknown")
        False -> port.ConnectionFailed("S3 transport error")
      }
    }),
  )
  let response = Response(status:, headers:, body:)
  case response.status {
    status if status >= 200 && status < 300 -> Ok(response)
    _ -> Error(http_error(response, conditional_write))
  }
}

fn http_error(response: Response, conditional: Bool) -> StorageError {
  let #(code, _) =
    bit_array.to_string(response.body)
    |> result.map(s3_xml.parse_error)
    |> result.unwrap(#("", ""))
  let status = "S3 HTTP " <> int.to_string(response.status)
  // An upstream message can echo secrets, so only emit fixed diagnostics.
  case response.status, code {
    412, _ | 409, "ConditionalRequestConflict" -> port.PreconditionFailed
    404, "NoSuchBucket" -> port.ConnectionFailed("S3 bucket not found")
    404, _ if conditional -> port.PreconditionFailed
    404, _ -> port.NotFound
    401, _ | 403, _ -> port.PermissionDenied
    301, _ | 307, _ ->
      port.ConnectionFailed(status <> " (check S3 region and endpoint)")
    n, _ if n >= 500 -> port.ConnectionFailed(status)
    _, _ -> port.IoError(status)
  }
}

@external(erlang, "open_loop_s3_ffi", "request")
fn http_request(
  method: Method,
  url: String,
  headers: List(#(String, String)),
  body: BitArray,
  connect_ms: Int,
  request_ms: Int,
) -> Result(#(Int, List(#(String, String)), BitArray), Nil)

type BlobPeer

fn blob_request(
  client: Client,
  path: String,
  method: String,
  hash: String,
  extra: List(#(String, String)),
) -> #(String, List(#(String, String))) {
  let target = client.bucket_path <> "/" <> key(client, path)
  let request = Request(method, client.authority, target, [], extra, hash)
  #(
    client.origin <> s3_sigv4.encode_path(target),
    s3_sigv4.sign(
      request,
      client.credentials,
      client.region,
      utc_time.amz_date_now(),
    ),
  )
}

fn upload_blob(
  client: Client,
  path: String,
  length: Int,
  digest: String,
  read: fn(Int) -> Result(port.BlobInput, Nil),
) -> Result(Nil, StorageError) {
  let #(url, headers) =
    blob_request(client, path, "PUT", digest, [
      #("if-none-match", "*"),
      #("content-length", int.to_string(length)),
      #("content-type", "application/octet-stream"),
    ])
  case
    stream_upload(
      url,
      headers,
      length,
      digest,
      read,
      connect_timeout_ms,
      request_timeout_ms,
    )
  {
    Ok(#(status, _, _)) if status >= 200 && status < 300 -> Ok(Nil)
    Ok(#(status, headers, body)) ->
      Error(http_error(Response(status, headers, body), True))
    Error("digest_mismatch") -> Error(port.DigestMismatch)
    Error("invalid_body") -> Error(port.InvalidBody)
    Error(_) -> Error(port.ConnectionFailed("S3 blob upload interrupted"))
  }
}

fn download_blob(
  client: Client,
  path: String,
) -> Result(port.BlobStream, StorageError) {
  let #(url, headers) =
    blob_request(client, path, "GET", s3_sigv4.empty_payload_hash, [])
  case stream_download(url, headers, connect_timeout_ms, request_timeout_ms) {
    Ok(peer) ->
      Ok(
        port.BlobStream(fn() { read_blob(peer, request_timeout_ms) }, fn() {
          close_blob(peer)
        }),
      )
    Error("not_found") -> Error(port.NotFound)
    Error(_) -> Error(port.ConnectionFailed("Could not open S3 blob download"))
  }
}

@external(erlang, "open_loop_s3_http", "upload_blob")
fn stream_upload(
  url: String,
  headers: List(#(String, String)),
  length: Int,
  digest: String,
  read: fn(Int) -> Result(port.BlobInput, Nil),
  connect_ms: Int,
  idle_ms: Int,
) -> Result(#(Int, List(#(String, String)), BitArray), String)

@external(erlang, "open_loop_s3_http", "open_blob")
fn stream_download(
  url: String,
  headers: List(#(String, String)),
  connect_ms: Int,
  idle_ms: Int,
) -> Result(BlobPeer, String)

@external(erlang, "open_loop_s3_http", "read_blob")
fn read_blob(peer: BlobPeer, idle_ms: Int) -> Result(Option(BitArray), Nil)

@external(erlang, "open_loop_s3_http", "close_blob")
fn close_blob(peer: BlobPeer) -> Nil
