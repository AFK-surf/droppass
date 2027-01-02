//// AFK ID ML-DSA-87 token verification, pre-revoked `afk_sid` and `revoked_before`
//// tracking (safe fallback while narrow tokens omit `sid`), and per-device revocable
//// DropPass Profile 4 session storage (pure S3/R2 CAS).

import crypto_kit
import gleam/bit_array
import gleam/dict.{type Dict}
import gleam/dynamic/decode
import gleam/http/request.{type Request}
import gleam/int
import gleam/json
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import jws
import open_loop/storage/port.{type Storage}
import utc_time

const clock_skew_seconds = 30

const max_session_index_retries = 8

pub const max_session_ttl_seconds = 86_400

pub type JVal {
  JObject(List(#(String, JVal)))
  JArray(List(JVal))
  JString(String)
  JInt(Int)
  JFloat(Float)
  JBool(Bool)
  JNull
}

pub type AuthConfig {
  AuthConfig(issuer: String, audience: String, jwks: Dict(String, BitArray))
}

pub type VerifiedAfkClaims {
  VerifiedAfkClaims(
    sub: String,
    afk_sid: Option(String),
    org_ids: List(String),
    jti: String,
    iat: Int,
    exp: Int,
  )
}

pub type AccountStatus {
  Active
  Suspended
  Deleted
}

pub type Session {
  Session(
    sub: String,
    device_id: String,
    afk_sid: Option(String),
    org_ids: List(String),
    token_hash: String,
    created_at: Int,
    expires_at: Int,
    revoked: Bool,
  )
}

pub type AuthError {
  InvalidToken
  AccountBlocked
  RevokedSession
  ExpiredSession
  StorageFailure(String)
}

@external(erlang, "droppass_v4_crypto_ffi", "mldsa87_verify_domain")
pub fn mldsa87_verify_domain(
  public_key: BitArray,
  ctx: BitArray,
  message: BitArray,
  signature: BitArray,
) -> Bool

pub fn mldsa87_generate_key() -> Result(#(BitArray, BitArray), String) {
  jws.mldsa87_generate_key() |> result.replace_error("mldsa87 keygen failed")
}

@external(erlang, "droppass_v4_crypto_ffi", "mldsa87_sign")
pub fn mldsa87_sign(
  secret_key: BitArray,
  message: BitArray,
) -> Result(BitArray, String)

@external(erlang, "droppass_v4_crypto_ffi", "mldsa87_sign_domain")
pub fn mldsa87_sign_domain(
  secret_key: BitArray,
  ctx: BitArray,
  message: BitArray,
) -> Result(BitArray, String)

pub fn ct_equal(a: BitArray, b: BitArray) -> Bool {
  crypto_kit.ct_equal(a, b)
}

pub fn b64url_encode(bytes: BitArray) -> String {
  crypto_kit.base64url_encode(bytes)
}

pub fn b64url_decode(encoded: String) -> Result(BitArray, Nil) {
  crypto_kit.base64url_decode(encoded)
}

@external(erlang, "droppass_v4_crypto_ffi", "json_decode_strict")
pub fn json_decode_strict(raw: BitArray) -> Result(JVal, String)

pub fn sha256_hex(bytes: BitArray) -> String {
  crypto_kit.sha256_hex(bytes)
}

fn int_to_bytes(value: Int) -> BitArray {
  bit_array.from_string(int.to_string(value))
}

pub fn sub_key_hash(sub: String) -> String {
  sha256_hex(bit_array.from_string(sub))
}

pub fn valid_ident(value: String) -> Bool {
  let bytes = bit_array.from_string(value)
  let len = bit_array.byte_size(bytes)
  len > 0 && len <= 128 && check_ident_bytes(bytes)
}

fn check_ident_bytes(bytes: BitArray) -> Bool {
  case bytes {
    <<>> -> True
    <<b, rest:bytes>>
      if b >= 65
      && b <= 90
      || b >= 97
      && b <= 122
      || b >= 48
      && b <= 57
      || b == 45
      || b == 95
    -> check_ident_bytes(rest)
    _ -> False
  }
}

pub fn valid_hex(value: String, expected_len: Int) -> Bool {
  string.length(value) == expected_len
  && check_hex_bytes(bit_array.from_string(value))
}

fn check_hex_bytes(bytes: BitArray) -> Bool {
  case bytes {
    <<>> -> True
    <<b, rest:bytes>> if b >= 48 && b <= 57 || b >= 97 && b <= 102 ->
      check_hex_bytes(rest)
    _ -> False
  }
}

pub fn parse_jwks(raw: String) -> Result(Dict(String, BitArray), String) {
  use doc <- result.try(json_decode_strict(bit_array.from_string(raw)))
  use pairs <- result.try(case doc {
    JObject(p) -> Ok(p)
    _ -> Error("invalid_jwks")
  })
  use keys <- result.try(case list.key_find(pairs, "keys") {
    Ok(JArray(items)) -> Ok(items)
    _ -> Error("invalid_jwks")
  })
  Ok(
    list.fold(keys, dict.new(), fn(acc, entry) {
      case entry {
        JObject(fields) ->
          case
            j_string(fields, "kty"),
            j_string(fields, "alg"),
            j_string(fields, "kid"),
            j_string(fields, "pub")
          {
            Ok("AKP"), Ok("ML-DSA-87"), Ok(kid), Ok(pub_b64) if kid != "" ->
              case b64url_decode(pub_b64) {
                Ok(pk) ->
                  case bit_array.byte_size(pk) == 2592 {
                    True -> dict.insert(acc, kid, pk)
                    False -> acc
                  }
                Error(_) -> acc
              }
            _, _, _, _ -> acc
          }
        _ -> acc
      }
    }),
  )
}

fn j_string(
  fields: List(#(String, JVal)),
  name: String,
) -> Result(String, String) {
  case list.key_find(fields, name) {
    Ok(JString(v)) -> Ok(v)
    _ -> Error("missing_" <> name)
  }
}

fn j_int(fields: List(#(String, JVal)), name: String) -> Result(Int, String) {
  case list.key_find(fields, name) {
    Ok(JInt(v)) -> Ok(v)
    _ -> Error("missing_" <> name)
  }
}

pub fn verify_afk_token(
  config: AuthConfig,
  token: String,
  now_unix: Int,
) -> Result(VerifiedAfkClaims, AuthError) {
  // The compact JWS verifier checks the algorithm and forbidden headers.
  // Keep strict JSON decoding here to reject duplicate keys in both objects.
  use header <- result.try(case string.split(token, ".") {
    [encoded, _, _] -> {
      use bytes <- result.try(
        b64url_decode(encoded) |> result.replace_error(InvalidToken),
      )
      strict_object(bytes)
    }
    _ -> Error(InvalidToken)
  })
  use kid <- result.try(
    j_string(header, "kid") |> result.replace_error(InvalidToken),
  )
  use pk <- result.try(
    dict.get(config.jwks, kid) |> result.replace_error(InvalidToken),
  )
  let key = jws.Jwk(Some(kid), Some("ML-DSA-87"), None, jws.MlDsa87Public(pk))
  use verified <- result.try(
    jws.verify_with_jwk(token, key, [jws.MlDsa87])
    |> result.replace_error(InvalidToken),
  )
  case verified.header.typ {
    Some("afk-identity+jwt") | Some("JWT") -> {
      use claims <- result.try(strict_object(verified.payload_bytes))
      validate_claims(config, claims, now_unix)
    }
    _ -> Error(InvalidToken)
  }
}

fn strict_object(bytes: BitArray) -> Result(List(#(String, JVal)), AuthError) {
  case json_decode_strict(bytes) {
    Ok(JObject(fields)) -> Ok(fields)
    _ -> Error(InvalidToken)
  }
}

fn validate_claims(
  config: AuthConfig,
  claims: List(#(String, JVal)),
  now_unix: Int,
) -> Result(VerifiedAfkClaims, AuthError) {
  use iss <- result.try(
    j_string(claims, "iss") |> result.replace_error(InvalidToken),
  )
  use aud <- result.try(
    j_string(claims, "aud") |> result.replace_error(InvalidToken),
  )
  use sub <- result.try(
    j_string(claims, "sub") |> result.replace_error(InvalidToken),
  )
  use jti <- result.try(
    j_string(claims, "jti") |> result.replace_error(InvalidToken),
  )
  use iat <- result.try(
    j_int(claims, "iat") |> result.replace_error(InvalidToken),
  )
  use exp <- result.try(
    j_int(claims, "exp") |> result.replace_error(InvalidToken),
  )
  let afk_sid = case list.key_find(claims, "sid") {
    Ok(JString(s)) if s != "" -> Some(s)
    _ -> None
  }
  let org_ids = extract_org_ids(claims)
  let nbf_ok = case list.key_find(claims, "nbf") {
    Error(_) -> True
    Ok(JInt(nbf)) -> nbf <= now_unix + clock_skew_seconds
    Ok(_) -> False
  }
  case
    iss == config.issuer
    && aud == config.audience
    && valid_ident(sub)
    && jti != ""
    && iat <= now_unix + clock_skew_seconds
    && nbf_ok
    && exp > now_unix
  {
    True -> Ok(VerifiedAfkClaims(sub:, afk_sid:, org_ids:, jti:, iat:, exp:))
    False -> Error(InvalidToken)
  }
}

fn append_unique_org(acc: List(String), org_id: String) -> List(String) {
  case valid_ident(org_id) && !list.contains(acc, org_id) {
    True -> [org_id, ..acc]
    False -> acc
  }
}

fn extract_org_ids_from_array(
  acc: List(String),
  items: List(JVal),
) -> List(String) {
  list.fold(items, acc, fn(cur, item) {
    case item {
      JString(s) -> append_unique_org(cur, s)
      JObject(fields) ->
        case list.key_find(fields, "org_id") {
          Ok(JString(s)) -> append_unique_org(cur, s)
          _ ->
            case list.key_find(fields, "id") {
              Ok(JString(s)) -> append_unique_org(cur, s)
              _ -> cur
            }
        }
      _ -> cur
    }
  })
}

fn extract_org_ids(claims: List(#(String, JVal))) -> List(String) {
  let with_single = case list.key_find(claims, "org_id") {
    Ok(JString(s)) -> append_unique_org([], s)
    _ -> []
  }
  let with_org_ids = case list.key_find(claims, "org_ids") {
    Ok(JArray(items)) -> extract_org_ids_from_array(with_single, items)
    _ -> with_single
  }
  let with_orgs = case list.key_find(claims, "orgs") {
    Ok(JArray(items)) -> extract_org_ids_from_array(with_org_ids, items)
    _ -> with_org_ids
  }
  list.reverse(with_orgs)
}

pub fn session_path(token_hash: String) -> String {
  "v4/sessions/" <> token_hash
}

pub fn jti_path(jti: String) -> String {
  "v4/jti/" <> sub_key_hash(jti)
}

pub fn sub_sessions_path(sub: String) -> String {
  "v4/sub_sessions/" <> sub_key_hash(sub)
}

pub fn account_status_path(sub: String) -> String {
  "v4/account_status/" <> sub_key_hash(sub)
}

pub fn revoked_sid_path(sub: String, afk_sid: String) -> String {
  "v4/revoked_sids/" <> sub_key_hash(sub <> "\u{0000}" <> afk_sid)
}

pub fn revoked_before_path(sub: String) -> String {
  "v4/revoked_before/" <> sub_key_hash(sub)
}

pub fn mark_sid_revoked(
  storage: Storage,
  sub: String,
  afk_sid: String,
) -> Result(Nil, AuthError) {
  case storage.put_if_none_match(revoked_sid_path(sub, afk_sid), <<"1":utf8>>) {
    Ok(_) | Error(port.PreconditionFailed) -> Ok(Nil)
    Error(_) -> Error(StorageFailure("storage_unavailable"))
  }
}

pub fn is_sid_revoked(
  storage: Storage,
  sub: String,
  afk_sid: String,
) -> Result(Bool, AuthError) {
  case storage.read_object(revoked_sid_path(sub, afk_sid)) {
    Ok(_) -> Ok(True)
    Error(port.NotFound) -> Ok(False)
    Error(_) -> Error(StorageFailure("storage_unavailable"))
  }
}

/// Records a monotonic `revoked_before` cutoff timestamp for `sub` (P1-F fallback
/// while AFK ID narrow tokens omit `sid`: any token issued at or before this time
/// cannot be exchanged after a `session.revoked` event).
pub fn mark_revoked_before(
  storage: Storage,
  sub: String,
  cutoff_unix: Int,
) -> Result(Nil, AuthError) {
  mark_revoked_before_cas(
    storage,
    revoked_before_path(sub),
    cutoff_unix,
    max_session_index_retries,
  )
}

fn mark_revoked_before_cas(
  storage: Storage,
  path: String,
  cutoff: Int,
  attempts: Int,
) -> Result(Nil, AuthError) {
  case storage.read_object(path) {
    Error(port.NotFound) ->
      case storage.put_if_none_match(path, int_to_bytes(cutoff)) {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 ->
          mark_revoked_before_cas(storage, path, cutoff, attempts - 1)
        Error(_) -> Error(StorageFailure("storage_unavailable"))
      }
    Ok(obj) -> {
      let cur = case bit_array.to_string(obj.bytes) {
        Ok(t) -> int.parse(string.trim(t)) |> result.unwrap(0)
        Error(_) -> 0
      }
      case cutoff <= cur {
        True -> Ok(Nil)
        False ->
          case storage.put_if_match(path, obj.etag, int_to_bytes(cutoff)) {
            Ok(_) -> Ok(Nil)
            Error(port.PreconditionFailed) if attempts > 1 ->
              mark_revoked_before_cas(storage, path, cutoff, attempts - 1)
            Error(_) -> Error(StorageFailure("storage_unavailable"))
          }
      }
    }
    Error(_) -> Error(StorageFailure("storage_unavailable"))
  }
}

pub fn read_revoked_before(
  storage: Storage,
  sub: String,
) -> Result(Int, AuthError) {
  case storage.read_object(revoked_before_path(sub)) {
    Error(port.NotFound) -> Ok(0)
    Error(_) -> Error(StorageFailure("storage_unavailable"))
    Ok(obj) ->
      case bit_array.to_string(obj.bytes) {
        Ok(t) ->
          int.parse(string.trim(t))
          |> result.replace_error(StorageFailure("invalid_revoked_before"))
        Error(_) -> Error(StorageFailure("invalid_revoked_before"))
      }
  }
}

fn status_to_string(status: AccountStatus) -> String {
  case status {
    Active -> "active"
    Suspended -> "suspended"
    Deleted -> "deleted"
  }
}

fn parse_account_status_record(
  raw: BitArray,
) -> Result(#(AccountStatus, Int), AuthError) {
  use text <- result.try(
    bit_array.to_string(raw)
    |> result.replace_error(StorageFailure("invalid_account_status")),
  )
  case string.trim(text) {
    "active" -> Ok(#(Active, 0))
    "suspended" -> Ok(#(Suspended, 0))
    "deleted" -> Ok(#(Deleted, 0))
    trimmed -> {
      let dec = {
        use status <- decode.field("status", decode.string)
        use last_event_seq <- decode.field("last_event_seq", decode.int)
        decode.success(#(status, last_event_seq))
      }
      case json.parse(trimmed, dec) {
        Ok(#("active", seq)) -> Ok(#(Active, seq))
        Ok(#("suspended", seq)) -> Ok(#(Suspended, seq))
        Ok(#("deleted", seq)) -> Ok(#(Deleted, seq))
        _ -> Error(StorageFailure("invalid_account_status"))
      }
    }
  }
}

fn encode_account_status_record(
  status: AccountStatus,
  event_seq: Int,
) -> BitArray {
  json.object([
    #("status", json.string(status_to_string(status))),
    #("last_event_seq", json.int(event_seq)),
  ])
  |> json.to_string
  |> bit_array.from_string
}

pub fn read_account_status(
  storage: Storage,
  sub: String,
) -> Result(AccountStatus, AuthError) {
  case storage.read_object(account_status_path(sub)) {
    Error(port.NotFound) -> Ok(Active)
    Error(_) -> Error(StorageFailure("storage_unavailable"))
    Ok(obj) ->
      parse_account_status_record(obj.bytes) |> result.map(fn(pair) { pair.0 })
  }
}

pub fn set_account_status(
  storage: Storage,
  sub: String,
  status: AccountStatus,
) -> Result(Nil, AuthError) {
  set_account_status_at(storage, sub, status, 0) |> result.replace(Nil)
}

/// Monotonic CAS account status update guarded by `event_seq` (`Deleted` is terminal).
/// When `event_seq > 0`:
/// - `event_seq < existing.last_event_seq` is ignored (`Ok(False)`).
/// - `event_seq == existing.last_event_seq` returns `Ok(existing == status)` so
///   same-event retries still finish session revocation safely.
pub fn set_account_status_at(
  storage: Storage,
  sub: String,
  status: AccountStatus,
  event_seq: Int,
) -> Result(Bool, AuthError) {
  set_status_cas(
    storage,
    account_status_path(sub),
    status,
    event_seq,
    max_session_index_retries,
  )
}

fn set_status_cas(
  storage: Storage,
  path: String,
  target: AccountStatus,
  event_seq: Int,
  attempts: Int,
) -> Result(Bool, AuthError) {
  case storage.read_object(path) {
    Error(port.NotFound) ->
      case
        storage.put_if_none_match(
          path,
          encode_account_status_record(target, event_seq),
        )
      {
        Ok(_) -> Ok(True)
        Error(port.PreconditionFailed) if attempts > 1 ->
          set_status_cas(storage, path, target, event_seq, attempts - 1)
        Error(_) -> Error(StorageFailure("storage_unavailable"))
      }
    Ok(obj) -> {
      use #(current, cur_seq) <- result.try(parse_account_status_record(
        obj.bytes,
      ))
      case current {
        Deleted -> Ok(event_seq >= cur_seq && target == Deleted)
        _ ->
          case event_seq > 0 && event_seq < cur_seq {
            True -> Ok(False)
            False ->
              case event_seq > 0 && event_seq == cur_seq {
                True -> Ok(current == target)
                False -> {
                  let next_seq = case event_seq > 0 {
                    True -> event_seq
                    False -> cur_seq
                  }
                  case
                    storage.put_if_match(
                      path,
                      obj.etag,
                      encode_account_status_record(target, next_seq),
                    )
                  {
                    Ok(_) -> Ok(True)
                    Error(port.PreconditionFailed) if attempts > 1 ->
                      set_status_cas(
                        storage,
                        path,
                        target,
                        event_seq,
                        attempts - 1,
                      )
                    Error(_) -> Error(StorageFailure("storage_unavailable"))
                  }
                }
              }
          }
      }
    }
    Error(_) -> Error(StorageFailure("storage_unavailable"))
  }
}

pub fn encode_session(session: Session) -> BitArray {
  json.object([
    #("sub", json.string(session.sub)),
    #("device_id", json.string(session.device_id)),
    #("afk_sid", case session.afk_sid {
      Some(s) -> json.string(s)
      None -> json.null()
    }),
    #("org_ids", json.array(session.org_ids, json.string)),
    #("token_hash", json.string(session.token_hash)),
    #("created_at", json.int(session.created_at)),
    #("expires_at", json.int(session.expires_at)),
    #("revoked", json.bool(session.revoked)),
  ])
  |> json.to_string
  |> bit_array.from_string
}

pub fn session_json(session: Session) -> json.Json {
  json.object([
    #("token_hash", json.string(session.token_hash)),
    #("device_id", json.string(session.device_id)),
    #("created_at", json.int(session.created_at)),
    #("expires_at", json.int(session.expires_at)),
    #("revoked", json.bool(session.revoked)),
  ])
}

pub fn decode_session(raw: BitArray) -> Result(Session, AuthError) {
  use text <- result.try(
    bit_array.to_string(raw) |> result.replace_error(InvalidToken),
  )
  let decoder = {
    use sub <- decode.field("sub", decode.string)
    use device_id <- decode.field("device_id", decode.string)
    use afk_sid <- decode.field("afk_sid", decode.optional(decode.string))
    use org_ids <- decode.optional_field(
      "org_ids",
      [],
      decode.list(decode.string),
    )
    use token_hash <- decode.field("token_hash", decode.string)
    use created_at <- decode.field("created_at", decode.int)
    use expires_at <- decode.optional_field(
      "expires_at",
      created_at + max_session_ttl_seconds,
      decode.int,
    )
    use revoked <- decode.field("revoked", decode.bool)
    decode.success(Session(
      sub:,
      device_id:,
      afk_sid:,
      org_ids:,
      token_hash:,
      created_at:,
      expires_at:,
      revoked:,
    ))
  }
  json.parse(text, decoder) |> result.replace_error(InvalidToken)
}

pub fn exchange_afk_token(
  storage: Storage,
  config: AuthConfig,
  token: String,
  device_id: String,
  now_unix: Int,
) -> Result(#(String, Session), AuthError) {
  case valid_ident(device_id) {
    False -> Error(InvalidToken)
    True -> {
      use claims <- result.try(verify_afk_token(config, token, now_unix))
      use status <- result.try(read_account_status(storage, claims.sub))
      case status {
        Active -> {
          use sid_revoked <- result.try(case claims.afk_sid {
            Some(sid) -> is_sid_revoked(storage, claims.sub, sid)
            None -> {
              use cutoff <- result.map(read_revoked_before(storage, claims.sub))
              cutoff > 0 && claims.iat <= cutoff
            }
          })
          case sid_revoked {
            True -> Error(RevokedSession)
            False -> {
              use _ <- result.try(
                storage.put_if_none_match(
                  jti_path(claims.jti),
                  int_to_bytes(claims.exp),
                )
                |> result.map_error(fn(err) {
                  case err {
                    port.PreconditionFailed -> InvalidToken
                    _ -> StorageFailure("storage_unavailable")
                  }
                }),
              )
              let assert Ok(bearer_bytes) = crypto_kit.random_bytes(32)
              let bearer = b64url_encode(bearer_bytes)
              let token_hash = sha256_hex(bearer_bytes)
              let session =
                Session(
                  sub: claims.sub,
                  device_id:,
                  afk_sid: claims.afk_sid,
                  org_ids: claims.org_ids,
                  token_hash:,
                  created_at: now_unix,
                  expires_at: now_unix + max_session_ttl_seconds,
                  revoked: False,
                )
              use _ <- result.try(
                storage.put_if_none_match(
                  session_path(token_hash),
                  encode_session(session),
                )
                |> result.replace_error(StorageFailure("storage_unavailable")),
              )
              use _ <- result.try(add_sub_session(
                storage,
                claims.sub,
                token_hash,
                max_session_index_retries,
              ))
              Ok(#(bearer, session))
            }
          }
        }
        _ -> Error(AccountBlocked)
      }
    }
  }
}

fn add_sub_session(
  storage: Storage,
  sub: String,
  token_hash: String,
  attempts: Int,
) -> Result(Nil, AuthError) {
  let path = sub_sessions_path(sub)
  case storage.read_object(path) {
    Error(port.NotFound) -> {
      let body =
        json.array([token_hash], json.string)
        |> json.to_string
        |> bit_array.from_string
      case storage.put_if_none_match(path, body) {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 ->
          add_sub_session(storage, sub, token_hash, attempts - 1)
        Error(_) -> Error(StorageFailure("storage_unavailable"))
      }
    }
    Ok(obj) -> {
      use hashes <- result.try(decode_hash_list(obj.bytes))
      let updated = case list.contains(hashes, token_hash) {
        True -> hashes
        False -> [token_hash, ..hashes]
      }
      let body =
        json.array(updated, json.string)
        |> json.to_string
        |> bit_array.from_string
      case storage.put_if_match(path, obj.etag, body) {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 ->
          add_sub_session(storage, sub, token_hash, attempts - 1)
        Error(_) -> Error(StorageFailure("storage_unavailable"))
      }
    }
    Error(_) -> Error(StorageFailure("storage_unavailable"))
  }
}

fn decode_hash_list(raw: BitArray) -> Result(List(String), AuthError) {
  use text <- result.try(
    bit_array.to_string(raw)
    |> result.replace_error(StorageFailure("invalid_index")),
  )
  json.parse(text, decode.list(decode.string))
  |> result.replace_error(StorageFailure("invalid_index"))
}

pub fn verify_session_bearer(
  storage: Storage,
  bearer: String,
) -> Result(Session, AuthError) {
  verify_session_bearer_at(storage, bearer, utc_time.now_seconds())
}

pub fn verify_session_bearer_at(
  storage: Storage,
  bearer: String,
  now_unix: Int,
) -> Result(Session, AuthError) {
  use bytes <- result.try(
    b64url_decode(bearer) |> result.replace_error(InvalidToken),
  )
  case bit_array.byte_size(bytes) == 32 {
    False -> Error(InvalidToken)
    True -> {
      let token_hash = sha256_hex(bytes)
      use obj <- result.try(
        storage.read_object(session_path(token_hash))
        |> result.map_error(fn(err) {
          case err {
            port.NotFound -> InvalidToken
            _ -> StorageFailure("storage_unavailable")
          }
        }),
      )
      use session <- result.try(decode_session(obj.bytes))
      use status <- result.try(read_account_status(storage, session.sub))
      case status {
        Active ->
          case session.revoked {
            True -> Error(RevokedSession)
            False ->
              case now_unix >= session.expires_at {
                True -> Error(ExpiredSession)
                False ->
                  case session.afk_sid {
                    Some(sid) ->
                      case is_sid_revoked(storage, session.sub, sid) {
                        Ok(True) -> Error(RevokedSession)
                        Ok(False) -> Ok(session)
                        Error(e) -> Error(e)
                      }
                    None ->
                      case read_revoked_before(storage, session.sub) {
                        Ok(cutoff)
                          if cutoff > 0 && session.created_at <= cutoff
                        -> Error(RevokedSession)
                        Ok(_) -> Ok(session)
                        Error(e) -> Error(e)
                      }
                  }
              }
          }
        _ -> Error(AccountBlocked)
      }
    }
  }
}

pub fn authorize_request(
  req: Request(body),
  storage: Storage,
) -> Result(Session, AuthError) {
  case request.get_header(req, "authorization") {
    Ok("Bearer " <> token) -> verify_session_bearer(storage, token)
    _ -> Error(InvalidToken)
  }
}

pub fn list_active_sessions(
  storage: Storage,
  sub: String,
  now_unix: Int,
) -> Result(List(Session), AuthError) {
  case storage.read_object(sub_sessions_path(sub)) {
    Error(port.NotFound) -> Ok([])
    Error(_) -> Error(StorageFailure("storage_unavailable"))
    Ok(obj) -> {
      use hashes <- result.try(decode_hash_list(obj.bytes))
      Ok(
        list.filter_map(hashes, fn(h) {
          case storage.read_object(session_path(h)) {
            Ok(sobj) ->
              case decode_session(sobj.bytes) {
                Ok(s) if !s.revoked && now_unix < s.expires_at -> Ok(s)
                _ -> Error(Nil)
              }
            Error(_) -> Error(Nil)
          }
        }),
      )
    }
  }
}

pub fn revoke_own_session(
  storage: Storage,
  sub: String,
  token_hash: String,
) -> Result(Bool, AuthError) {
  case valid_hex(token_hash, 64) {
    False -> Error(InvalidToken)
    True ->
      case storage.read_object(session_path(token_hash)) {
        Error(port.NotFound) -> Ok(False)
        Error(_) -> Error(StorageFailure("storage_unavailable"))
        Ok(obj) -> {
          use session <- result.try(decode_session(obj.bytes))
          case session.sub == sub {
            False -> Ok(False)
            True -> {
              use _ <- result.try(revoke_session_hash(storage, token_hash))
              Ok(True)
            }
          }
        }
      }
  }
}

pub fn revoke_session_hash(
  storage: Storage,
  token_hash: String,
) -> Result(Nil, AuthError) {
  revoke_hash_cas(storage, token_hash, max_session_index_retries)
}

fn revoke_hash_cas(
  storage: Storage,
  token_hash: String,
  attempts: Int,
) -> Result(Nil, AuthError) {
  let path = session_path(token_hash)
  case storage.read_object(path) {
    Error(port.NotFound) -> Ok(Nil)
    Ok(obj) -> {
      use session <- result.try(decode_session(obj.bytes))
      case session.revoked {
        True -> Ok(Nil)
        False ->
          case
            storage.put_if_match(
              path,
              obj.etag,
              encode_session(Session(..session, revoked: True)),
            )
          {
            Ok(_) -> Ok(Nil)
            Error(port.PreconditionFailed) if attempts > 1 ->
              revoke_hash_cas(storage, token_hash, attempts - 1)
            Error(_) -> Error(StorageFailure("storage_unavailable"))
          }
      }
    }
    Error(_) -> Error(StorageFailure("storage_unavailable"))
  }
}

pub fn revoke_matching_sessions(
  storage: Storage,
  sub: String,
  predicate: fn(Session) -> Bool,
) -> Result(Int, AuthError) {
  case storage.read_object(sub_sessions_path(sub)) {
    Error(port.NotFound) -> Ok(0)
    Error(_) -> Error(StorageFailure("storage_unavailable"))
    Ok(obj) -> {
      use hashes <- result.try(decode_hash_list(obj.bytes))
      list.try_fold(hashes, 0, fn(count, h) {
        case storage.read_object(session_path(h)) {
          Error(port.NotFound) -> Ok(count)
          Ok(sobj) -> {
            use session <- result.try(decode_session(sobj.bytes))
            case !session.revoked && predicate(session) {
              True -> {
                use _ <- result.try(revoke_session_hash(storage, h))
                Ok(count + 1)
              }
              False -> Ok(count)
            }
          }
          Error(_) -> Error(StorageFailure("storage_unavailable"))
        }
      })
    }
  }
}
