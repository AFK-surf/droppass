//// Dual-end mutual approval single-commit-point relay (Profile 4 /v4).
//// - Vault-namespaced callers carrying ML-DSA-87 `caller_sign_pk` and member registration sig;
////   every `ApprovalRecord` carries that registration credential so approvers verify end-to-end (P0-B).
//// - Server clock validation (`±300s`), structured pending slot reservations that never drop
////   unexpired slots on transient failures or NotFound, slot release on write failure, and strict
////   `vault_id` filtering on lists.
//// - `decide_approval` checks active membership FIRST (404 isolation — P2-B), re-verifies caller
////   and standing plugin grant are still active before approving (BUG-A1), supports `cancelled`,
////   requires `expected_blob_sha256` with `blob_ref`, and preserves `OutcomeUnknown -> 504`.
//// - Idempotent `create_plugin_grant` retry re-indexes without clearing `revoked`.

import crypto_kit
import droppass/sync_events.{type Bus}
import droppass/v4_afk_auth
import droppass/v4_store
import gleam/bit_array
import gleam/dynamic/decode
import gleam/int
import gleam/json.{type Json}
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import open_loop/storage/port.{type Storage}

pub const max_ttl_seconds = 86_400

pub const v4_max_pending_approvals = 32

pub const v4_approval_clock_skew_secs = 300

const approval_req_sign_ctx = "droppass/p4-approval-req/v4"

const approval_resp_sign_ctx = "droppass/p4-approval-resp/v4"

const caller_reg_sign_ctx = "droppass/p4-caller-reg/v4"

const plugin_grant_sign_ctx = "droppass/p4-plugin-grant/v4"

const max_index_cas_retries = 8

pub type Caller {
  Caller(
    caller_id: String,
    vault_id: String,
    disk_pk_hash: String,
    caller_sign_pk: BitArray,
    registration_sig: BitArray,
    token_hash: String,
    registered_by: String,
    active: Bool,
  )
}

pub type PluginGrant {
  PluginGrant(
    grant_id: String,
    vault_id: String,
    plugin_id: String,
    grant_scope: String,
    granted_by: String,
    author_signature: BitArray,
    revoked: Bool,
    created_at: Int,
  )
}

pub type ApprovalStatus {
  Pending
  Resolved(
    decision: String,
    decided_by: String,
    decided_at: Int,
    response_envelope: String,
    blob_ref: Option(String),
    approver_signature: String,
    plugin_grant_id: Option(String),
  )
}

pub type ApprovalRecord {
  ApprovalRecord(
    req_id: String,
    vault_id: String,
    caller_id: String,
    source: String,
    grant_kind: String,
    request_envelope: String,
    created_at: Int,
    ttl_secs: Int,
    req_eph_pk_hash: String,
    req_eph_pk_b64: String,
    eph_is_memory_only: Bool,
    caller_signature: String,
    caller_sign_pk: String,
    registered_by: String,
    registration_sig: String,
    status: ApprovalStatus,
  )
}

type PendingSlot {
  PendingSlot(req_id: String, expires_at: Int)
}

pub type ApprovalError {
  InvalidRequest(String)
  CallerUnauthorized
  AlreadyExists
  AlreadyDecided(ApprovalRecord)
  NotPending
  Expired
  NotFound
  BlobDigestMismatch
  TooManyPending
  OutcomeUnknown
  StorageFailure
}

pub fn caller_path(vault_id: String, caller_id: String) -> String {
  "v4/callers/" <> vault_id <> "/" <> v4_afk_auth.sub_key_hash(caller_id)
}

pub fn approval_path(req_id: String) -> String {
  "v4/approvals/" <> req_id
}

pub fn pending_index_path(vault_id: String) -> String {
  "v4/vault_approvals/" <> vault_id
}

pub fn approval_blob_path(req_id: String, blob_ref: String) -> String {
  "v4/approval_blobs/" <> req_id <> "/" <> blob_ref
}

pub fn plugin_grant_path(vault_id: String, grant_id: String) -> String {
  "v4/plugin_grants/" <> vault_id <> "/" <> v4_afk_auth.sub_key_hash(grant_id)
}

pub fn plugin_grant_index_path(vault_id: String) -> String {
  "v4/plugin_grants_index/" <> vault_id
}

pub fn approval_channel(vault_id: String) -> String {
  let tag =
    string.slice(v4_afk_auth.sub_key_hash("v4-approval:" <> vault_id), 0, 32)
  "droppass:sync:" <> vault_id <> ":" <> tag
}

pub fn broadcast(bus: Bus, vault_id: String, payload: String) -> Nil {
  sync_events.publish(bus, approval_channel(vault_id), payload)
}

pub fn broadcast_disconnect(bus: Bus, vault_id: String, sub: String) -> Nil {
  let evt =
    json.object([
      #("event", json.string("member.removed")),
      #("vault_id", json.string(vault_id)),
      #("sub", json.string(sub)),
    ])
    |> json.to_string
  broadcast(bus, vault_id, evt)
}

fn cbor_head(major: Int, value: Int) -> BitArray {
  case value {
    n if n < 24 -> <<major:size(3), n:size(5)>>
    n if n <= 255 -> <<major:size(3), 24:size(5), n:size(8)>>
    n if n <= 65_535 -> <<major:size(3), 25:size(5), n:size(16)>>
    n if n <= 4_294_967_295 -> <<major:size(3), 26:size(5), n:size(32)>>
    n -> <<major:size(3), 27:size(5), n:size(64)>>
  }
}

fn cbor_text(s: String) -> BitArray {
  let b = bit_array.from_string(s)
  bit_array.append(cbor_head(3, bit_array.byte_size(b)), b)
}

fn cbor_bytes(b: BitArray) -> BitArray {
  bit_array.append(cbor_head(2, bit_array.byte_size(b)), b)
}

fn grant_kind_cbor(grant_kind: String) -> Result(BitArray, ApprovalError) {
  case grant_kind {
    "once" -> Ok(bit_array.concat([cbor_head(4, 1), cbor_text("once")]))
    "short_lived:" <> raw ->
      case int.parse(raw) {
        Ok(secs) if secs > 0 && secs <= max_ttl_seconds ->
          Ok(
            bit_array.concat([
              cbor_head(4, 2),
              cbor_text("short_lived"),
              cbor_head(0, secs),
            ]),
          )
        _ -> Error(InvalidRequest("invalid_grant_kind"))
      }
    "plugin_standing:" <> rest ->
      case string.split_once(rest, ":") {
        Ok(#(plugin_id, grant_scope)) if plugin_id != "" && grant_scope != "" ->
          Ok(
            bit_array.concat([
              cbor_head(4, 3),
              cbor_text("plugin_standing"),
              cbor_text(plugin_id),
              cbor_text(grant_scope),
            ]),
          )
        _ -> Error(InvalidRequest("invalid_grant_kind"))
      }
    _ -> Error(InvalidRequest("invalid_grant_kind"))
  }
}

pub fn encode_caller_reg_body(
  vault_id: String,
  caller_id: String,
  disk_pk_hash: String,
  caller_sign_pk: BitArray,
) -> BitArray {
  bit_array.concat([
    cbor_head(4, 6),
    cbor_head(0, 4),
    cbor_text(caller_reg_sign_ctx),
    cbor_text(vault_id),
    cbor_text(caller_id),
    cbor_text(disk_pk_hash),
    cbor_bytes(caller_sign_pk),
  ])
}

pub fn encode_plugin_grant_body(
  grant_id: String,
  vault_id: String,
  plugin_id: String,
  grant_scope: String,
  granted_by: String,
) -> BitArray {
  bit_array.concat([
    cbor_head(4, 7),
    cbor_head(0, 4),
    cbor_text(plugin_grant_sign_ctx),
    cbor_text(grant_id),
    cbor_text(vault_id),
    cbor_text(plugin_id),
    cbor_text(grant_scope),
    cbor_text(granted_by),
  ])
}

pub fn encode_approval_request_sign_body(
  rec: ApprovalRecord,
  env_bytes: BitArray,
  eph_bytes: BitArray,
) -> Result(BitArray, ApprovalError) {
  use gk <- result.map(grant_kind_cbor(rec.grant_kind))
  bit_array.concat([
    cbor_head(4, 11),
    cbor_head(0, 4),
    cbor_text(approval_req_sign_ctx),
    cbor_text(rec.req_id),
    cbor_text(rec.vault_id),
    cbor_text(rec.caller_id),
    cbor_text(rec.source),
    gk,
    cbor_text(v4_afk_auth.sha256_hex(env_bytes)),
    cbor_head(0, rec.created_at),
    cbor_head(0, rec.ttl_secs),
    cbor_bytes(eph_bytes),
  ])
}

pub fn encode_approval_response_sign_body(
  req_id: String,
  vault_id: String,
  decision: String,
  decided_by: String,
  response_envelope_bytes: BitArray,
) -> BitArray {
  bit_array.concat([
    cbor_head(4, 7),
    cbor_head(0, 4),
    cbor_text(approval_resp_sign_ctx),
    cbor_text(req_id),
    cbor_text(vault_id),
    cbor_text(decision),
    cbor_text(decided_by),
    cbor_text(v4_afk_auth.sha256_hex(response_envelope_bytes)),
  ])
}

pub fn caller_credential_json(c: Caller) -> Json {
  json.object([
    #("caller_id", json.string(c.caller_id)),
    #("vault_id", json.string(c.vault_id)),
    #("disk_pk_hash", json.string(c.disk_pk_hash)),
    #(
      "caller_sign_pk",
      json.string(v4_afk_auth.b64url_encode(c.caller_sign_pk)),
    ),
    #("registered_by", json.string(c.registered_by)),
    #(
      "registration_sig",
      json.string(v4_afk_auth.b64url_encode(c.registration_sig)),
    ),
    #("active", json.bool(c.active)),
  ])
}

pub fn register_caller(
  storage: Storage,
  vault_id: String,
  caller_id: String,
  disk_pk_hash: String,
  caller_sign_pk: BitArray,
  registration_sig: BitArray,
  registered_by: String,
) -> Result(#(Caller, String), ApprovalError) {
  case
    v4_afk_auth.valid_hex(vault_id, 32)
    && v4_afk_auth.valid_ident(caller_id)
    && v4_afk_auth.valid_hex(disk_pk_hash, 64)
    && bit_array.byte_size(caller_sign_pk) == 2592
    && bit_array.byte_size(registration_sig) == 4627
    && v4_afk_auth.valid_ident(registered_by)
  {
    False -> Error(InvalidRequest("invalid_caller"))
    True -> {
      use #(head, _) <- result.try(
        v4_store.read_head(storage, vault_id)
        |> result.replace_error(CallerUnauthorized),
      )
      use member <- result.try(
        v4_store.find_active_member(head, registered_by)
        |> result.replace_error(CallerUnauthorized),
      )
      let reg_body =
        encode_caller_reg_body(
          vault_id,
          caller_id,
          disk_pk_hash,
          caller_sign_pk,
        )
      case
        v4_afk_auth.mldsa87_verify_domain(
          member.user_sign_pk,
          <<caller_reg_sign_ctx:utf8>>,
          reg_body,
          registration_sig,
        )
      {
        False -> Error(CallerUnauthorized)
        True -> {
          let assert Ok(token_bytes) = crypto_kit.random_bytes(32)
          let token = v4_afk_auth.b64url_encode(token_bytes)
          let token_hash = v4_afk_auth.sha256_hex(token_bytes)
          let caller =
            Caller(
              caller_id:,
              vault_id:,
              disk_pk_hash:,
              caller_sign_pk:,
              registration_sig:,
              token_hash:,
              registered_by:,
              active: True,
            )
          storage.put_if_none_match(
            caller_path(vault_id, caller_id),
            encode_caller(caller),
          )
          |> result.replace(#(caller, token))
          |> result.map_error(fn(err) {
            case err {
              port.PreconditionFailed -> AlreadyExists
              port.OutcomeUnknown(_) -> OutcomeUnknown
              _ -> StorageFailure
            }
          })
        }
      }
    }
  }
}

fn encode_caller(c: Caller) -> BitArray {
  json.object([
    #("caller_id", json.string(c.caller_id)),
    #("vault_id", json.string(c.vault_id)),
    #("disk_pk_hash", json.string(c.disk_pk_hash)),
    #(
      "caller_sign_pk",
      json.string(v4_afk_auth.b64url_encode(c.caller_sign_pk)),
    ),
    #(
      "registration_sig",
      json.string(v4_afk_auth.b64url_encode(c.registration_sig)),
    ),
    #("token_hash", json.string(c.token_hash)),
    #("registered_by", json.string(c.registered_by)),
    #("active", json.bool(c.active)),
  ])
  |> json.to_string
  |> bit_array.from_string
}

pub fn read_caller(
  storage: Storage,
  vault_id: String,
  caller_id: String,
) -> Result(#(Caller, String), ApprovalError) {
  case
    v4_afk_auth.valid_hex(vault_id, 32) && v4_afk_auth.valid_ident(caller_id)
  {
    False -> Error(CallerUnauthorized)
    True -> {
      use obj <- result.try(
        storage.read_object(caller_path(vault_id, caller_id))
        |> result.replace_error(CallerUnauthorized),
      )
      use text <- result.try(
        bit_array.to_string(obj.bytes)
        |> result.replace_error(CallerUnauthorized),
      )
      let decoder = {
        use id <- decode.field("caller_id", decode.string)
        use vid <- decode.field("vault_id", decode.string)
        use disk_pk_hash <- decode.field("disk_pk_hash", decode.string)
        use pk_b64 <- decode.field("caller_sign_pk", decode.string)
        use reg_b64 <- decode.field("registration_sig", decode.string)
        use token_hash <- decode.field("token_hash", decode.string)
        use registered_by <- decode.field("registered_by", decode.string)
        use active <- decode.field("active", decode.bool)
        decode.success(#(
          id,
          vid,
          disk_pk_hash,
          pk_b64,
          reg_b64,
          token_hash,
          registered_by,
          active,
        ))
      }
      use
        #(
          id,
          vid,
          disk_pk_hash,
          pk_b64,
          reg_b64,
          token_hash,
          registered_by,
          active,
        )
      <- result.try(
        json.parse(text, decoder) |> result.replace_error(CallerUnauthorized),
      )
      use caller_sign_pk <- result.try(
        v4_afk_auth.b64url_decode(pk_b64)
        |> result.replace_error(CallerUnauthorized),
      )
      use registration_sig <- result.try(
        v4_afk_auth.b64url_decode(reg_b64)
        |> result.replace_error(CallerUnauthorized),
      )
      Ok(#(
        Caller(
          caller_id: id,
          vault_id: vid,
          disk_pk_hash:,
          caller_sign_pk:,
          registration_sig:,
          token_hash:,
          registered_by:,
          active:,
        ),
        obj.etag,
      ))
    }
  }
}

pub fn revoke_caller(
  storage: Storage,
  vault_id: String,
  caller_id: String,
) -> Result(Nil, ApprovalError) {
  use #(caller, etag) <- result.try(read_caller(storage, vault_id, caller_id))
  let revoked = Caller(..caller, active: False)
  storage.put_if_match(
    caller_path(vault_id, caller_id),
    etag,
    encode_caller(revoked),
  )
  |> result.replace(Nil)
  |> result.map_error(fn(err) {
    case err {
      port.OutcomeUnknown(_) -> OutcomeUnknown
      _ -> StorageFailure
    }
  })
}

fn verify_caller_active(
  storage: Storage,
  head: v4_store.VaultHead,
  vault_id: String,
  caller_id: String,
) -> Result(Caller, ApprovalError) {
  use #(caller, _) <- result.try(read_caller(storage, vault_id, caller_id))
  case caller.active && caller.vault_id == vault_id {
    False -> Error(CallerUnauthorized)
    True -> {
      use _ <- result.try(
        v4_store.find_active_member(head, caller.registered_by)
        |> result.replace_error(CallerUnauthorized),
      )
      case v4_afk_auth.read_account_status(storage, caller.registered_by) {
        Ok(v4_afk_auth.Active) -> Ok(caller)
        _ -> Error(CallerUnauthorized)
      }
    }
  }
}

pub fn verify_caller_token(
  storage: Storage,
  vault_id: String,
  caller_id: String,
  token: String,
) -> Result(Caller, ApprovalError) {
  use #(caller, _) <- result.try(read_caller(storage, vault_id, caller_id))
  use raw <- result.try(
    v4_afk_auth.b64url_decode(token) |> result.replace_error(CallerUnauthorized),
  )
  case
    bit_array.byte_size(raw) == 32
    && caller.active
    && caller.vault_id == vault_id
  {
    False -> Error(CallerUnauthorized)
    True -> {
      let actual = v4_afk_auth.sha256_hex(raw)
      case
        v4_afk_auth.ct_equal(
          bit_array.from_string(actual),
          bit_array.from_string(caller.token_hash),
        )
      {
        False -> Error(CallerUnauthorized)
        True -> {
          use #(head, _) <- result.try(
            v4_store.read_head(storage, vault_id)
            |> result.replace_error(CallerUnauthorized),
          )
          verify_caller_active(storage, head, vault_id, caller_id)
        }
      }
    }
  }
}

pub fn approval_json(rec: ApprovalRecord) -> Json {
  approval_json_at(rec, rec.created_at)
}

pub fn approval_json_at(rec: ApprovalRecord, now_unix: Int) -> Json {
  let status_fields = case rec.status {
    Pending ->
      case now_unix >= rec.created_at + rec.ttl_secs {
        True -> [#("status", json.string("expired"))]
        False -> [#("status", json.string("pending"))]
      }
    Resolved(
      decision,
      decided_by,
      decided_at,
      response_envelope,
      blob_ref,
      approver_signature,
      plugin_grant_id,
    ) -> [
      #("status", json.string("resolved")),
      #("decision", json.string(decision)),
      #("decided_by", json.string(decided_by)),
      #("decided_at", json.int(decided_at)),
      #("response_envelope", json.string(response_envelope)),
      #("approver_signature", json.string(approver_signature)),
      #("blob_ref", case blob_ref {
        Some(b) -> json.string(b)
        None -> json.null()
      }),
      #("plugin_grant_id", json.nullable(plugin_grant_id, json.string)),
    ]
  }
  json.object([
    #("req_id", json.string(rec.req_id)),
    #("vault_id", json.string(rec.vault_id)),
    #("caller_id", json.string(rec.caller_id)),
    #("source", json.string(rec.source)),
    #("grant_kind", json.string(rec.grant_kind)),
    #("request_envelope", json.string(rec.request_envelope)),
    #("created_at", json.int(rec.created_at)),
    #("ttl_secs", json.int(rec.ttl_secs)),
    #("req_eph_pk_hash", json.string(rec.req_eph_pk_hash)),
    #("req_eph_pk", json.string(rec.req_eph_pk_b64)),
    #("eph_is_memory_only", json.bool(rec.eph_is_memory_only)),
    #("caller_signature", json.string(rec.caller_signature)),
    #("caller_sign_pk", json.string(rec.caller_sign_pk)),
    #("registered_by", json.string(rec.registered_by)),
    #("registration_sig", json.string(rec.registration_sig)),
    ..status_fields
  ])
}

pub fn decode_approval(raw: BitArray) -> Result(ApprovalRecord, ApprovalError) {
  use text <- result.try(
    bit_array.to_string(raw)
    |> result.replace_error(InvalidRequest("invalid_approval")),
  )
  let decoder = {
    use req_id <- decode.field("req_id", decode.string)
    use vault_id <- decode.field("vault_id", decode.string)
    use caller_id <- decode.field("caller_id", decode.string)
    use source <- decode.field("source", decode.string)
    use grant_kind <- decode.field("grant_kind", decode.string)
    use request_envelope <- decode.field("request_envelope", decode.string)
    use created_at <- decode.field("created_at", decode.int)
    use ttl_secs <- decode.field("ttl_secs", decode.int)
    use req_eph_pk_hash <- decode.field("req_eph_pk_hash", decode.string)
    use req_eph_pk_b64 <- decode.field("req_eph_pk", decode.string)
    use eph_is_memory_only <- decode.field("eph_is_memory_only", decode.bool)
    use caller_signature <- decode.field("caller_signature", decode.string)
    use caller_sign_pk <- decode.optional_field(
      "caller_sign_pk",
      "",
      decode.string,
    )
    use registered_by <- decode.optional_field(
      "registered_by",
      "",
      decode.string,
    )
    use registration_sig <- decode.optional_field(
      "registration_sig",
      "",
      decode.string,
    )
    use status_str <- decode.field("status", decode.string)
    case status_str {
      "pending" | "expired" ->
        decode.success(ApprovalRecord(
          req_id:,
          vault_id:,
          caller_id:,
          source:,
          grant_kind:,
          request_envelope:,
          created_at:,
          ttl_secs:,
          req_eph_pk_hash:,
          req_eph_pk_b64:,
          eph_is_memory_only:,
          caller_signature:,
          caller_sign_pk:,
          registered_by:,
          registration_sig:,
          status: Pending,
        ))
      "resolved" -> {
        use decision <- decode.field("decision", decode.string)
        use decided_by <- decode.field("decided_by", decode.string)
        use decided_at <- decode.field("decided_at", decode.int)
        use response_envelope <- decode.field(
          "response_envelope",
          decode.string,
        )
        use blob_ref <- decode.field("blob_ref", decode.optional(decode.string))
        use approver_signature <- decode.field(
          "approver_signature",
          decode.string,
        )
        use plugin_grant_id <- decode.optional_field(
          "plugin_grant_id",
          None,
          decode.optional(decode.string),
        )
        decode.success(ApprovalRecord(
          req_id:,
          vault_id:,
          caller_id:,
          source:,
          grant_kind:,
          request_envelope:,
          created_at:,
          ttl_secs:,
          req_eph_pk_hash:,
          req_eph_pk_b64:,
          eph_is_memory_only:,
          caller_signature:,
          caller_sign_pk:,
          registered_by:,
          registration_sig:,
          status: Resolved(
            decision:,
            decided_by:,
            decided_at:,
            response_envelope:,
            blob_ref:,
            approver_signature:,
            plugin_grant_id:,
          ),
        ))
      }
      _ ->
        decode.failure(
          ApprovalRecord(
            "",
            "",
            "",
            "",
            "",
            "",
            0,
            0,
            "",
            "",
            False,
            "",
            "",
            "",
            "",
            Pending,
          ),
          "invalid_status",
        )
    }
  }
  json.parse(text, decoder)
  |> result.replace_error(InvalidRequest("invalid_approval"))
}

pub fn read_approval(
  storage: Storage,
  req_id: String,
) -> Result(#(ApprovalRecord, String), ApprovalError) {
  case v4_afk_auth.valid_ident(req_id) {
    False -> Error(InvalidRequest("invalid_req_id"))
    True -> {
      use obj <- result.try(
        storage.read_object(approval_path(req_id))
        |> result.map_error(fn(err) {
          case err {
            port.NotFound -> NotFound
            _ -> StorageFailure
          }
        }),
      )
      use rec <- result.map(decode_approval(obj.bytes))
      #(rec, obj.etag)
    }
  }
}

pub fn validity_status(
  created_at: Int,
  ttl_secs: Int,
  now_unix: Int,
) -> Result(Nil, ApprovalError) {
  case ttl_secs < 1 || ttl_secs > max_ttl_seconds {
    True -> Error(InvalidRequest("invalid_approval_ttl"))
    False ->
      case now_unix < created_at {
        True -> Error(InvalidRequest("approval_not_yet_valid"))
        False ->
          case now_unix - created_at >= ttl_secs {
            True -> Error(Expired)
            False -> Ok(Nil)
          }
      }
  }
}

pub fn submit_approval(
  storage: Storage,
  bus: Bus,
  caller_token: String,
  req: ApprovalRecord,
  now_unix: Int,
) -> Result(ApprovalRecord, ApprovalError) {
  use _ <- result.try(
    case bit_array.byte_size(bit_array.from_string(req.source)) <= 256 {
      True -> Ok(Nil)
      False -> Error(InvalidRequest("invalid_source"))
    },
  )
  use caller <- result.try(verify_caller_token(
    storage,
    req.vault_id,
    req.caller_id,
    caller_token,
  ))
  use env_bytes <- result.try(
    v4_afk_auth.b64url_decode(req.request_envelope)
    |> result.replace_error(InvalidRequest("invalid_request_envelope")),
  )
  use eph_bytes <- result.try(
    v4_afk_auth.b64url_decode(req.req_eph_pk_b64)
    |> result.replace_error(InvalidRequest("invalid_req_eph_pk")),
  )
  use caller_sig <- result.try(
    v4_afk_auth.b64url_decode(req.caller_signature)
    |> result.replace_error(InvalidRequest("invalid_caller_signature")),
  )
  use sign_body <- result.try(encode_approval_request_sign_body(
    req,
    env_bytes,
    eph_bytes,
  ))
  let eph_hash = v4_afk_auth.sha256_hex(eph_bytes)
  let clock_ok =
    int.absolute_value(req.created_at - now_unix) <= v4_approval_clock_skew_secs
  let valid_basics =
    v4_afk_auth.valid_ident(req.req_id)
    && v4_afk_auth.valid_hex(req.vault_id, 32)
    && bit_array.byte_size(env_bytes) > 0
    && clock_ok
    && req.ttl_secs >= 1
    && req.ttl_secs <= max_ttl_seconds
    && req.eph_is_memory_only
    && bit_array.byte_size(eph_bytes) == 1216
    && !v4_afk_auth.ct_equal(
      bit_array.from_string(eph_hash),
      bit_array.from_string(caller.disk_pk_hash),
    )
  case valid_basics {
    False -> Error(InvalidRequest("invalid_approval_request"))
    True -> {
      use _ <- result.try(validity_status(
        req.created_at,
        req.ttl_secs,
        now_unix,
      ))
      case
        v4_afk_auth.mldsa87_verify_domain(
          caller.caller_sign_pk,
          <<approval_req_sign_ctx:utf8>>,
          sign_body,
          caller_sig,
        )
      {
        False -> Error(InvalidRequest("invalid_caller_signature"))
        True -> {
          use _ <- result.try(validate_standing_grant_format(req.grant_kind))
          // Fast-path idempotent retry or conflict before reserving a pending slot.
          use existing_opt <- result.try(
            case read_approval(storage, req.req_id) {
              Ok(#(existing, _)) -> Ok(Some(existing))
              Error(NotFound) -> Ok(None)
              Error(_) -> Error(StorageFailure)
            },
          )
          case existing_opt {
            Some(existing)
              if existing.vault_id == req.vault_id
              && existing.caller_id == req.caller_id
              && existing.caller_signature == req.caller_signature
            -> {
              // Ensure pending index contains the existing pending approval on retry.
              use _ <- result.map(
                case
                  existing.status,
                  validity_status(
                    existing.created_at,
                    existing.ttl_secs,
                    now_unix,
                  )
                {
                  Pending, Ok(Nil) ->
                    reserve_pending_slot(
                      storage,
                      existing.vault_id,
                      existing.req_id,
                      existing.created_at + existing.ttl_secs,
                      now_unix,
                      max_index_cas_retries,
                    )
                  _, _ -> Ok(Nil)
                },
              )
              existing
            }
            Some(_) -> Error(AlreadyExists)
            None -> {
              let expires_at = req.created_at + req.ttl_secs
              use _ <- result.try(reserve_pending_slot(
                storage,
                req.vault_id,
                req.req_id,
                expires_at,
                now_unix,
                max_index_cas_retries,
              ))
              // Embed caller registration credential directly on ApprovalRecord (P0-B).
              let stored =
                ApprovalRecord(
                  ..req,
                  req_eph_pk_hash: eph_hash,
                  caller_sign_pk: v4_afk_auth.b64url_encode(
                    caller.caller_sign_pk,
                  ),
                  registered_by: caller.registered_by,
                  registration_sig: v4_afk_auth.b64url_encode(
                    caller.registration_sig,
                  ),
                  status: Pending,
                )
              let body =
                approval_json_at(stored, now_unix)
                |> json.to_string
                |> bit_array.from_string
              case storage.put_if_none_match(approval_path(req.req_id), body) {
                Ok(_) -> {
                  let evt =
                    json.object([
                      #("event", json.string("approval.created")),
                      #("req_id", json.string(stored.req_id)),
                      #("vault_id", json.string(stored.vault_id)),
                      #("source", json.string(stored.source)),
                    ])
                    |> json.to_string
                  broadcast(bus, stored.vault_id, evt)
                  Ok(stored)
                }
                Error(port.PreconditionFailed) ->
                  // Never delete an existing approval's pending slot on duplicate/race.
                  case read_approval(storage, req.req_id) {
                    Ok(#(existing, _))
                      if existing.vault_id == stored.vault_id
                      && existing.caller_id == stored.caller_id
                      && existing.caller_signature == stored.caller_signature
                    -> {
                      use _ <- result.map(
                        case
                          existing.status,
                          validity_status(
                            existing.created_at,
                            existing.ttl_secs,
                            now_unix,
                          )
                        {
                          Pending, Ok(Nil) ->
                            reserve_pending_slot(
                              storage,
                              existing.vault_id,
                              existing.req_id,
                              existing.created_at + existing.ttl_secs,
                              now_unix,
                              max_index_cas_retries,
                            )
                          _, _ -> Ok(Nil)
                        },
                      )
                      existing
                    }
                    Ok(#(existing, _)) if existing.vault_id == stored.vault_id ->
                      Error(AlreadyExists)
                    Ok(_) -> {
                      // req_id belongs to a different vault; release only our stray reservation.
                      let _ =
                        release_pending_slot(
                          storage,
                          stored.vault_id,
                          stored.req_id,
                          max_index_cas_retries,
                        )
                      Error(AlreadyExists)
                    }
                    Error(_) -> Error(AlreadyExists)
                  }
                Error(port.OutcomeUnknown(_)) ->
                  case read_approval(storage, req.req_id) {
                    Ok(#(existing, _))
                      if existing.vault_id == stored.vault_id
                      && existing.caller_id == stored.caller_id
                      && existing.caller_signature == stored.caller_signature
                    -> Ok(existing)
                    Ok(_) -> Error(AlreadyExists)
                    Error(_) -> Error(OutcomeUnknown)
                  }
                // Never delete the shared pending slot on transient S3 503/network errors;
                // another concurrent submit of the same req_id may have committed the body.
                Error(_) -> Error(StorageFailure)
              }
            }
          }
        }
      }
    }
  }
}

fn validate_standing_grant_format(grant_kind: String) -> Result(Nil, ApprovalError) {
  case grant_kind {
    "plugin_standing:" <> rest ->
      case string.split_once(rest, ":") {
        Ok(#(plugin_id, grant_scope)) ->
          case v4_afk_auth.valid_ident(plugin_id) && grant_scope != "" {
            True -> Ok(Nil)
            False -> Error(InvalidRequest("invalid_grant_kind"))
          }
        Error(_) -> Error(InvalidRequest("invalid_grant_kind"))
      }
    _ -> Ok(Nil)
  }
}

fn verify_plugin_grant_id_if_supplied(
  storage: Storage,
  req: ApprovalRecord,
  plugin_grant_id: Option(String),
) -> Result(Option(String), ApprovalError) {
  case plugin_grant_id {
    None ->
      check_standing_grant_if_needed(storage, req)
      |> result.replace(None)
    Some(gid) ->
      case v4_afk_auth.valid_ident(gid) {
        False -> Error(InvalidRequest("invalid_plugin_grant_id"))
        True ->
          case read_plugin_grant(storage, req.vault_id, gid) {
            Ok(g) if !g.revoked && g.vault_id == req.vault_id ->
              case req.grant_kind {
                "plugin_standing:" <> rest ->
                  case string.split_once(rest, ":") {
                    Ok(#(plugin_id, grant_scope))
                      if g.plugin_id == plugin_id
                      && g.grant_scope == grant_scope
                    -> Ok(Some(gid))
                    Ok(_) -> Error(CallerUnauthorized)
                    Error(_) -> Error(InvalidRequest("invalid_grant_kind"))
                  }
                _ -> Ok(Some(gid))
              }
            Ok(_) -> Error(CallerUnauthorized)
            Error(NotFound) -> Error(CallerUnauthorized)
            Error(e) -> Error(e)
          }
      }
  }
}

fn check_standing_grant_if_needed(
  storage: Storage,
  req: ApprovalRecord,
) -> Result(Nil, ApprovalError) {
  case req.grant_kind {
    "plugin_standing:" <> rest ->
      case string.split_once(rest, ":") {
        Ok(#(plugin_id, grant_scope)) ->
          case list_plugin_grants(storage, req.vault_id) {
            Ok(grants) ->
              case
                list.any(grants, fn(g) {
                  g.plugin_id == plugin_id
                  && !g.revoked
                  && g.grant_scope == grant_scope
                })
              {
                True -> Ok(Nil)
                False -> Error(CallerUnauthorized)
              }
            Error(e) -> Error(e)
          }
        Error(_) -> Error(InvalidRequest("invalid_grant_kind"))
      }
    _ -> Ok(Nil)
  }
}

fn encode_pending_slots(slots: List(PendingSlot)) -> BitArray {
  json.array(slots, fn(s) {
    json.object([
      #("req_id", json.string(s.req_id)),
      #("expires_at", json.int(s.expires_at)),
    ])
  })
  |> json.to_string
  |> bit_array.from_string
}

fn decode_pending_slots(
  raw: BitArray,
) -> Result(List(PendingSlot), ApprovalError) {
  use text <- result.try(
    bit_array.to_string(raw) |> result.replace_error(StorageFailure),
  )
  let slot_dec = {
    use req_id <- decode.field("req_id", decode.string)
    use expires_at <- decode.field("expires_at", decode.int)
    decode.success(PendingSlot(req_id:, expires_at:))
  }
  case json.parse(text, decode.list(slot_dec)) {
    Ok(slots) -> Ok(slots)
    Error(_) ->
      json.parse(text, decode.list(decode.string))
      |> result.map(fn(ids) { list.map(ids, fn(id) { PendingSlot(id, 0) }) })
      |> result.replace_error(StorageFailure)
  }
}

fn confirm_pending_slot(
  storage: Storage,
  path: String,
  req_id: String,
) -> Result(Nil, ApprovalError) {
  case storage.read_object(path) {
    Ok(obj) ->
      case decode_pending_slots(obj.bytes) {
        Ok(slots) ->
          case list.any(slots, fn(s) { s.req_id == req_id }) {
            True -> Ok(Nil)
            False -> Error(OutcomeUnknown)
          }
        Error(_) -> Error(OutcomeUnknown)
      }
    Error(_) -> Error(OutcomeUnknown)
  }
}

/// Reserves a slot using server clock; never drops unexpired reservations on
/// `NotFound` or transient storage failures; reads back on `OutcomeUnknown`.
fn reserve_pending_slot(
  storage: Storage,
  vault_id: String,
  req_id: String,
  expires_at: Int,
  now_unix: Int,
  attempts: Int,
) -> Result(Nil, ApprovalError) {
  let path = pending_index_path(vault_id)
  case storage.read_object(path) {
    Error(port.NotFound) -> {
      let body = encode_pending_slots([PendingSlot(req_id, expires_at)])
      case storage.put_if_none_match(path, body) {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 ->
          reserve_pending_slot(
            storage,
            vault_id,
            req_id,
            expires_at,
            now_unix,
            attempts - 1,
          )
        Error(port.OutcomeUnknown(_)) ->
          confirm_pending_slot(storage, path, req_id)
        Error(_) -> Error(StorageFailure)
      }
    }
    Ok(obj) -> {
      use slots <- result.try(decode_pending_slots(obj.bytes))
      let active_slots =
        list.filter(slots, fn(slot) {
          case read_approval(storage, slot.req_id) {
            Ok(#(r, _)) ->
              case r.vault_id == vault_id, r.status {
                True, Pending ->
                  validity_status(r.created_at, r.ttl_secs, now_unix) == Ok(Nil)
                _, _ -> False
              }
            Error(NotFound) -> now_unix < slot.expires_at
            Error(_) -> True
          }
        })
      case list.any(active_slots, fn(s) { s.req_id == req_id }) {
        True -> Ok(Nil)
        False ->
          case list.length(active_slots) >= v4_max_pending_approvals {
            True -> Error(TooManyPending)
            False -> {
              let body =
                encode_pending_slots([
                  PendingSlot(req_id, expires_at),
                  ..active_slots
                ])
              case storage.put_if_match(path, obj.etag, body) {
                Ok(_) -> Ok(Nil)
                Error(port.PreconditionFailed) if attempts > 1 ->
                  reserve_pending_slot(
                    storage,
                    vault_id,
                    req_id,
                    expires_at,
                    now_unix,
                    attempts - 1,
                  )
                Error(port.OutcomeUnknown(_)) ->
                  confirm_pending_slot(storage, path, req_id)
                Error(_) -> Error(StorageFailure)
              }
            }
          }
      }
    }
    Error(_) -> Error(StorageFailure)
  }
}

fn release_pending_slot(
  storage: Storage,
  vault_id: String,
  req_id: String,
  attempts: Int,
) -> Result(Nil, ApprovalError) {
  let path = pending_index_path(vault_id)
  case storage.read_object(path) {
    Error(_) -> Ok(Nil)
    Ok(obj) ->
      case decode_pending_slots(obj.bytes) {
        Error(_) -> Ok(Nil)
        Ok(slots) -> {
          let next = list.filter(slots, fn(s) { s.req_id != req_id })
          case list.length(next) == list.length(slots) {
            True -> Ok(Nil)
            False ->
              case
                storage.put_if_match(path, obj.etag, encode_pending_slots(next))
              {
                Ok(_) -> Ok(Nil)
                Error(port.PreconditionFailed) if attempts > 1 ->
                  release_pending_slot(storage, vault_id, req_id, attempts - 1)
                Error(_) -> Ok(Nil)
              }
          }
        }
      }
  }
}

pub fn list_pending_approvals(
  storage: Storage,
  vault_id: String,
  now_unix: Int,
) -> Result(List(ApprovalRecord), ApprovalError) {
  case storage.read_object(pending_index_path(vault_id)) {
    Error(port.NotFound) -> Ok([])
    Error(_) -> Error(StorageFailure)
    Ok(obj) -> {
      use slots <- result.try(decode_pending_slots(obj.bytes))
      Ok(
        list.filter_map(slots, fn(slot) {
          case read_approval(storage, slot.req_id) {
            Ok(#(r, _)) ->
              case r.vault_id == vault_id, r.status {
                True, Pending ->
                  case validity_status(r.created_at, r.ttl_secs, now_unix) {
                    Ok(Nil) -> Ok(r)
                    Error(_) -> Error(Nil)
                  }
                _, _ -> Error(Nil)
              }
            Error(_) -> Error(Nil)
          }
        }),
      )
    }
  }
}

fn decode_string_list(raw: BitArray) -> Result(List(String), ApprovalError) {
  use text <- result.try(
    bit_array.to_string(raw) |> result.replace_error(StorageFailure),
  )
  json.parse(text, decode.list(decode.string))
  |> result.replace_error(StorageFailure)
}

/// Single-commit-point CAS decision:
/// 1. Checks active vault membership FIRST (404 isolation — P2-B).
/// 2. Re-verifies caller and standing plugin grant are still active before approving (BUG-A1).
/// 3. Supports `approved`, `denied`, and `cancelled` terminal states (BUG-A1).
/// 4. Requires `expected_blob_sha256` whenever `blob_ref` is attached.
/// 5. Reads back on `OutcomeUnknown` before surfacing 504.
pub fn decide_approval(
  storage: Storage,
  bus: Bus,
  req_id: String,
  decision: String,
  decided_by: String,
  response_envelope: String,
  approver_signature: String,
  blob_ref: Option(String),
  expected_blob_sha256: Option(String),
  plugin_grant_id: Option(String),
  now_unix: Int,
) -> Result(ApprovalRecord, ApprovalError) {
  case
    decision == "approved" || decision == "denied" || decision == "cancelled"
  {
    False -> Error(InvalidRequest("invalid_decision"))
    True -> {
      use #(current, etag) <- result.try(read_approval(storage, req_id))
      // P2-B: authenticate vault membership BEFORE revealing AlreadyDecided or Expired.
      use #(head, _) <- result.try(
        v4_store.read_head(storage, current.vault_id)
        |> result.replace_error(NotFound),
      )
      use approver <- result.try(
        v4_store.find_active_member(head, decided_by)
        |> result.replace_error(NotFound),
      )
      case current.status {
        Resolved(_, _, _, _, _, _, _) -> Error(AlreadyDecided(current))
        Pending -> {
          use _ <- result.try(validity_status(
            current.created_at,
            current.ttl_secs,
            now_unix,
          ))
          // BUG-A1: re-verify caller and standing plugin grant are still active before approving.
          use resolved_grant_id <- result.try(case decision {
            "approved" -> {
              use _ <- result.try(verify_caller_active(
                storage,
                head,
                current.vault_id,
                current.caller_id,
              ))
              verify_plugin_grant_id_if_supplied(
                storage,
                current,
                plugin_grant_id,
              )
            }
            _ -> Ok(None)
          })
          use resp_bytes <- result.try(
            v4_afk_auth.b64url_decode(response_envelope)
            |> result.replace_error(InvalidRequest("invalid_response_envelope")),
          )
          use sig_bytes <- result.try(
            v4_afk_auth.b64url_decode(approver_signature)
            |> result.replace_error(InvalidRequest("invalid_approver_signature")),
          )
          let sig_body =
            encode_approval_response_sign_body(
              req_id,
              current.vault_id,
              decision,
              decided_by,
              resp_bytes,
            )
          case
            v4_afk_auth.mldsa87_verify_domain(
              approver.user_sign_pk,
              <<approval_resp_sign_ctx:utf8>>,
              sig_body,
              sig_bytes,
            )
          {
            False -> Error(InvalidRequest("invalid_approver_signature"))
            True -> {
              use _ <- result.try(verify_blob_if_attached(
                storage,
                req_id,
                blob_ref,
                expected_blob_sha256,
              ))
              let resolved =
                ApprovalRecord(
                  ..current,
                  status: Resolved(
                    decision:,
                    decided_by:,
                    decided_at: now_unix,
                    response_envelope:,
                    blob_ref:,
                    approver_signature:,
                    plugin_grant_id: resolved_grant_id,
                  ),
                )
              let body =
                approval_json_at(resolved, now_unix)
                |> json.to_string
                |> bit_array.from_string
              case storage.put_if_match(approval_path(req_id), etag, body) {
                Ok(_) -> {
                  let evt =
                    json.object([
                      #("event", json.string("approval.resolved")),
                      #("req_id", json.string(resolved.req_id)),
                      #("vault_id", json.string(resolved.vault_id)),
                      #("decision", json.string(decision)),
                      #("decided_by", json.string(decided_by)),
                      #(
                        "plugin_grant_id",
                        json.nullable(resolved_grant_id, json.string),
                      ),
                    ])
                    |> json.to_string
                  broadcast(bus, resolved.vault_id, evt)
                  Ok(resolved)
                }
                Error(port.PreconditionFailed) ->
                  case read_approval(storage, req_id) {
                    Ok(#(winner, _)) -> Error(AlreadyDecided(winner))
                    Error(err) -> Error(err)
                  }
                Error(port.OutcomeUnknown(_)) ->
                  case read_approval(storage, req_id) {
                    Ok(#(winner, _)) ->
                      case winner.status {
                        Resolved(d, db, _, re, _, asig, pg)
                          if d == decision
                          && db == decided_by
                          && re == response_envelope
                          && asig == approver_signature
                          && pg == resolved_grant_id
                        -> Ok(winner)
                        Resolved(_, _, _, _, _, _, _) ->
                          Error(AlreadyDecided(winner))
                        Pending -> Error(OutcomeUnknown)
                      }
                    Error(_) -> Error(OutcomeUnknown)
                  }
                Error(_) -> Error(StorageFailure)
              }
            }
          }
        }
      }
    }
  }
}

fn verify_blob_if_attached(
  storage: Storage,
  req_id: String,
  blob_ref: Option(String),
  expected_sha: Option(String),
) -> Result(Nil, ApprovalError) {
  case blob_ref, expected_sha {
    None, _ -> Ok(Nil)
    Some(_), None -> Error(InvalidRequest("missing_blob_sha256"))
    Some(bref), Some(exp) ->
      case
        v4_afk_auth.valid_ident(bref)
        && v4_afk_auth.valid_hex(string.lowercase(exp), 64)
      {
        False -> Error(InvalidRequest("invalid_blob_ref"))
        True -> {
          use obj <- result.try(
            storage.read_object(approval_blob_path(req_id, bref))
            |> result.map_error(fn(err) {
              case err {
                port.NotFound -> InvalidRequest("missing_blob")
                _ -> StorageFailure
              }
            }),
          )
          case
            v4_afk_auth.ct_equal(
              bit_array.from_string(v4_afk_auth.sha256_hex(obj.bytes)),
              bit_array.from_string(string.lowercase(exp)),
            )
          {
            True -> Ok(Nil)
            False -> Error(BlobDigestMismatch)
          }
        }
      }
  }
}

pub fn put_approval_blob(
  storage: Storage,
  req_id: String,
  blob_ref: String,
  data: BitArray,
  expected_sha256: Option(String),
  now_unix: Int,
) -> Result(String, ApprovalError) {
  case
    v4_afk_auth.valid_ident(req_id)
    && v4_afk_auth.valid_ident(blob_ref)
    && bit_array.byte_size(data) > 0
  {
    False -> Error(InvalidRequest("invalid_blob"))
    True -> {
      use #(rec, _) <- result.try(read_approval(storage, req_id))
      case rec.status {
        Resolved(_, _, _, _, _, _, _) -> Error(NotPending)
        Pending -> {
          use _ <- result.try(validity_status(
            rec.created_at,
            rec.ttl_secs,
            now_unix,
          ))
          let actual = v4_afk_auth.sha256_hex(data)
          let ok_digest = case expected_sha256 {
            None -> True
            Some(exp) ->
              v4_afk_auth.ct_equal(
                bit_array.from_string(actual),
                bit_array.from_string(string.lowercase(exp)),
              )
          }
          case ok_digest {
            False -> Error(BlobDigestMismatch)
            True ->
              case
                storage.put_if_none_match(
                  approval_blob_path(req_id, blob_ref),
                  data,
                )
              {
                Ok(_) -> Ok(actual)
                Error(port.PreconditionFailed) -> Error(AlreadyExists)
                Error(port.OutcomeUnknown(_)) -> Error(OutcomeUnknown)
                Error(_) -> Error(StorageFailure)
              }
          }
        }
      }
    }
  }
}

pub fn get_approval_blob(
  storage: Storage,
  req_id: String,
  blob_ref: String,
) -> Result(BitArray, ApprovalError) {
  case v4_afk_auth.valid_ident(req_id) && v4_afk_auth.valid_ident(blob_ref) {
    False -> Error(InvalidRequest("invalid_blob"))
    True ->
      storage.read_object(approval_blob_path(req_id, blob_ref))
      |> result.map(fn(obj) { obj.bytes })
      |> result.map_error(fn(err) {
        case err {
          port.NotFound -> NotFound
          _ -> StorageFailure
        }
      })
  }
}

// --- Q2: Owner/Admin-signed standing plugin grants ---

pub fn create_plugin_grant(
  storage: Storage,
  grant: PluginGrant,
) -> Result(PluginGrant, ApprovalError) {
  case
    v4_afk_auth.valid_ident(grant.grant_id)
    && v4_afk_auth.valid_hex(grant.vault_id, 32)
    && v4_afk_auth.valid_ident(grant.plugin_id)
    && grant.grant_scope != ""
    && bit_array.byte_size(grant.author_signature) == 4627
  {
    False -> Error(InvalidRequest("invalid_plugin_grant"))
    True -> {
      use #(head, _) <- result.try(
        v4_store.read_head(storage, grant.vault_id)
        |> result.replace_error(CallerUnauthorized),
      )
      use actor <- result.try(
        v4_store.find_active_member(head, grant.granted_by)
        |> result.replace_error(CallerUnauthorized),
      )
      case actor.role == "owner" || actor.role == "admin" {
        False -> Error(CallerUnauthorized)
        True -> {
          let body =
            encode_plugin_grant_body(
              grant.grant_id,
              grant.vault_id,
              grant.plugin_id,
              grant.grant_scope,
              grant.granted_by,
            )
          case
            v4_afk_auth.mldsa87_verify_domain(
              actor.user_sign_pk,
              <<plugin_grant_sign_ctx:utf8>>,
              body,
              grant.author_signature,
            )
          {
            False -> Error(CallerUnauthorized)
            True -> {
              let stored = PluginGrant(..grant, revoked: False)
              let path = plugin_grant_path(grant.vault_id, grant.grant_id)
              use result_grant <- result.try(
                case
                  storage.put_if_none_match(path, encode_plugin_grant(stored))
                {
                  Ok(_) -> Ok(stored)
                  Error(port.PreconditionFailed) ->
                    // Idempotent retry completes missing index without un-revoking.
                    case
                      read_plugin_grant(storage, grant.vault_id, grant.grant_id)
                    {
                      Ok(existing) -> {
                        let matches =
                          existing.grant_id == grant.grant_id
                          && existing.vault_id == grant.vault_id
                          && existing.plugin_id == grant.plugin_id
                          && existing.grant_scope == grant.grant_scope
                          && existing.granted_by == grant.granted_by
                          && v4_afk_auth.ct_equal(
                            existing.author_signature,
                            grant.author_signature,
                          )
                        case matches {
                          True -> Ok(existing)
                          False -> Error(AlreadyExists)
                        }
                      }
                      Error(err) -> Error(err)
                    }
                  Error(port.OutcomeUnknown(_)) -> Error(OutcomeUnknown)
                  Error(_) -> Error(StorageFailure)
                },
              )
              use _ <- result.map(index_plugin_grant(
                storage,
                grant.vault_id,
                grant.grant_id,
                max_index_cas_retries,
              ))
              result_grant
            }
          }
        }
      }
    }
  }
}

fn confirm_plugin_grant_index(
  storage: Storage,
  path: String,
  grant_id: String,
) -> Result(Nil, ApprovalError) {
  case storage.read_object(path) {
    Ok(obj) ->
      case decode_string_list(obj.bytes) {
        Ok(ids) ->
          case list.contains(ids, grant_id) {
            True -> Ok(Nil)
            False -> Error(OutcomeUnknown)
          }
        Error(_) -> Error(OutcomeUnknown)
      }
    Error(_) -> Error(OutcomeUnknown)
  }
}

fn index_plugin_grant(
  storage: Storage,
  vault_id: String,
  grant_id: String,
  attempts: Int,
) -> Result(Nil, ApprovalError) {
  let path = plugin_grant_index_path(vault_id)
  case storage.read_object(path) {
    Error(port.NotFound) -> {
      let body =
        json.array([grant_id], json.string)
        |> json.to_string
        |> bit_array.from_string
      case storage.put_if_none_match(path, body) {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 ->
          index_plugin_grant(storage, vault_id, grant_id, attempts - 1)
        Error(port.OutcomeUnknown(_)) ->
          confirm_plugin_grant_index(storage, path, grant_id)
        Error(_) -> Error(StorageFailure)
      }
    }
    Ok(obj) -> {
      use ids <- result.try(decode_string_list(obj.bytes))
      let updated = case list.contains(ids, grant_id) {
        True -> ids
        False -> [grant_id, ..ids]
      }
      let body =
        json.array(updated, json.string)
        |> json.to_string
        |> bit_array.from_string
      case storage.put_if_match(path, obj.etag, body) {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 ->
          index_plugin_grant(storage, vault_id, grant_id, attempts - 1)
        Error(port.OutcomeUnknown(_)) ->
          confirm_plugin_grant_index(storage, path, grant_id)
        Error(_) -> Error(StorageFailure)
      }
    }
    Error(_) -> Error(StorageFailure)
  }
}

pub fn revoke_plugin_grant(
  storage: Storage,
  vault_id: String,
  grant_id: String,
) -> Result(Nil, ApprovalError) {
  let path = plugin_grant_path(vault_id, grant_id)
  use obj <- result.try(
    storage.read_object(path) |> result.replace_error(NotFound),
  )
  use grant <- result.try(decode_plugin_grant(obj.bytes))
  let revoked = PluginGrant(..grant, revoked: True)
  storage.put_if_match(path, obj.etag, encode_plugin_grant(revoked))
  |> result.replace(Nil)
  |> result.map_error(fn(err) {
    case err {
      port.OutcomeUnknown(_) -> OutcomeUnknown
      _ -> StorageFailure
    }
  })
}

pub fn read_plugin_grant(
  storage: Storage,
  vault_id: String,
  grant_id: String,
) -> Result(PluginGrant, ApprovalError) {
  use obj <- result.try(
    storage.read_object(plugin_grant_path(vault_id, grant_id))
    |> result.replace_error(NotFound),
  )
  decode_plugin_grant(obj.bytes)
}

pub fn list_plugin_grants(
  storage: Storage,
  vault_id: String,
) -> Result(List(PluginGrant), ApprovalError) {
  case storage.read_object(plugin_grant_index_path(vault_id)) {
    Error(port.NotFound) -> Ok([])
    Error(_) -> Error(StorageFailure)
    Ok(obj) -> {
      use ids <- result.try(decode_string_list(obj.bytes))
      Ok(
        list.filter_map(ids, fn(id) {
          read_plugin_grant(storage, vault_id, id) |> result.replace_error(Nil)
        }),
      )
    }
  }
}

pub fn plugin_grant_json(g: PluginGrant) -> Json {
  json.object([
    #("grant_id", json.string(g.grant_id)),
    #("vault_id", json.string(g.vault_id)),
    #("plugin_id", json.string(g.plugin_id)),
    #("scope", json.string(g.grant_scope)),
    #("granted_by", json.string(g.granted_by)),
    #(
      "author_signature",
      json.string(v4_afk_auth.b64url_encode(g.author_signature)),
    ),
    #("revoked", json.bool(g.revoked)),
    #("created_at", json.int(g.created_at)),
  ])
}

fn encode_plugin_grant(g: PluginGrant) -> BitArray {
  json.object([
    #("grant_id", json.string(g.grant_id)),
    #("vault_id", json.string(g.vault_id)),
    #("plugin_id", json.string(g.plugin_id)),
    #("grant_scope", json.string(g.grant_scope)),
    #("granted_by", json.string(g.granted_by)),
    #(
      "author_signature",
      json.string(v4_afk_auth.b64url_encode(g.author_signature)),
    ),
    #("revoked", json.bool(g.revoked)),
    #("created_at", json.int(g.created_at)),
  ])
  |> json.to_string
  |> bit_array.from_string
}

fn decode_plugin_grant(raw: BitArray) -> Result(PluginGrant, ApprovalError) {
  use text <- result.try(
    bit_array.to_string(raw)
    |> result.replace_error(InvalidRequest("invalid_plugin_grant")),
  )
  let decoder = {
    use grant_id <- decode.field("grant_id", decode.string)
    use vault_id <- decode.field("vault_id", decode.string)
    use plugin_id <- decode.field("plugin_id", decode.string)
    use grant_scope <- decode.field("grant_scope", decode.string)
    use granted_by <- decode.field("granted_by", decode.string)
    use sig_b64 <- decode.field("author_signature", decode.string)
    use revoked <- decode.field("revoked", decode.bool)
    use created_at <- decode.field("created_at", decode.int)
    decode.success(#(
      grant_id,
      vault_id,
      plugin_id,
      grant_scope,
      granted_by,
      sig_b64,
      revoked,
      created_at,
    ))
  }
  use
    #(
      grant_id,
      vault_id,
      plugin_id,
      grant_scope,
      granted_by,
      sig_b64,
      revoked,
      created_at,
    )
  <- result.try(
    json.parse(text, decoder)
    |> result.replace_error(InvalidRequest("invalid_plugin_grant")),
  )
  use author_signature <- result.try(
    v4_afk_auth.b64url_decode(sig_b64)
    |> result.replace_error(InvalidRequest("invalid_plugin_grant")),
  )
  Ok(PluginGrant(
    grant_id:,
    vault_id:,
    plugin_id:,
    grant_scope:,
    granted_by:,
    author_signature:,
    revoked:,
    created_at:,
  ))
}
