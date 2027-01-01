//// Pure S3/R2 CAS storage layer for DropPass Profile 4 (zero PostgreSQL).
//// - Hard CBOR nesting depth cap (`max_cbor_depth = 8`) defending against crafted payloads.
//// - Verified immutable content-addressed writes (reads back on S3 409/412).
//// - Full deterministic CBOR decoding for AccountKeyset (binding `user_enc_pk` in
////   recovery endorsements, strict `recovery_pub` validation, endorsed jump catch-up)
////   and VaultManifest (immutable `vault_nonce`/`creator_sub`/`org_id`, epoch-key coverage).
//// - Batch `RemoveMemberAndRekey` with unified zero-owner admin/member succession,
////   BUG-M2 `promote_owner_sub` guard, endorsed member self-rotation preserving key history,
////   bounded head indexes with manifest log markers, and org membership whitelist.

import droppass/v4_afk_auth
import gleam/bit_array
import gleam/dict.{type Dict}
import gleam/dynamic/decode.{type Decoder}
import gleam/int
import gleam/json.{type Json}
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import open_loop/storage/port.{type Storage}

const max_index_cas_retries = 8
const max_cbor_depth = 8
const max_head_bytes = 524_288
const max_head_log_refs = 256
const max_head_manifest_refs = 128

const keyset_sign_ctx = "droppass/p4-keyset/v4"
const recovery_endorse_ctx = "droppass/p4-recovery-endorse/v4"
const manifest_sign_ctx = "droppass/p4-manifest/v4"
const commit_sign_ctx = "droppass/p4-commit/v4"
const hybrid_client_share_bytes = 1216
const hybrid_server_share_bytes = 1120
const mldsa87_pk_bytes = 2592
const mldsa87_sig_bytes = 4627

pub type KeysetRecord {
  KeysetRecord(
    sub: String,
    key_version: Int,
    user_sign_pk: BitArray,
    recovery_pub: String,
    body_cbor: BitArray,
    signature: BitArray,
  )
}

pub type DecodedKeysetBody {
  DecodedKeysetBody(
    sub: String,
    key_version: Int,
    user_enc_pk: BitArray,
    user_sign_pk: BitArray,
    recovery_pub: String,
    sealed_root: String,
    recovery_sign_pk: BitArray,
    recovery_endorsement: BitArray,
    endorsed_key_version: Int,
    transfer_authorization: Option(BitArray),
    device_count: Int,
    updated_by_device: String,
  )
}

pub type MemberPin {
  MemberPin(
    enc_pk_hash: String,
    sign_pk_hash: String,
    recovery_sign_pk_hash: String,
  )
}

pub type Member {
  Member(
    sub: String,
    role: String,
    user_enc_pk_hash: String,
    user_sign_pk_hash: String,
    recovery_sign_pk_hash: String,
    user_sign_pk: BitArray,
  )
}

pub type DirectoryMember {
  DirectoryMember(
    sub: String,
    role: String,
    user_enc_pk: BitArray,
    user_sign_pk: BitArray,
    user_enc_pk_hash: String,
    user_sign_pk_hash: String,
    recovery_sign_pk_hash: String,
    key_version: Int,
  )
}

pub type RotationProofRecord {
  RotationProofRecord(
    target_sub: String,
    key_version: Int,
    new_recovery_pub: String,
    new_recovery_sign_pk: BitArray,
    prev_recovery_sign_pk: BitArray,
    recovery_endorsement: BitArray,
  )
}

pub type ManifestEntry {
  ManifestEntry(
    manifest_cbor: BitArray,
    author_sub: String,
    author_signature: BitArray,
    succession: Bool,
    rotation_proof: Option(RotationProofRecord),
  )
}

pub type VaultDirectory {
  VaultDirectory(
    vault_id: String,
    manifest_rev: Int,
    epoch: Int,
    succession: Bool,
    members: List(DirectoryMember),
    rotation_proof: Option(RotationProofRecord),
  )
}

pub type DecodedManifest {
  DecodedManifest(
    vault_nonce: String,
    org_id: Option(String),
    manifest_rev: Int,
    key_epoch: Int,
    creator_sub: String,
    members: List(Member),
    full_members: List(DirectoryMember),
    epoch_key_subs: List(#(String, Int)),
    genesis_vault_id: String,
  )
}

pub type VaultHead {
  VaultHead(
    vault_id: String,
    vault_nonce: String,
    creator_sub: String,
    seq: Int,
    epoch: Int,
    manifest_rev: Int,
    manifest_hash: String,
    generation: String,
    org_id: Option(String),
    rekey_pending: Bool,
    members: List(Member),
    removed_members: List(String),
    pending_removals: List(String),
    pinned_keys: Dict(String, MemberPin),
    member_key_versions: Dict(String, Int),
    manifest_refs: Dict(Int, String),
    log_refs: Dict(Int, String),
    versions: Dict(String, Int),
  )
}

pub type CommitRecord {
  CommitRecord(
    vault_id: String,
    epoch: Int,
    item_id: String,
    field_key: String,
    ver: Int,
    base_ver: Int,
    nonce: BitArray,
    ciphertext: BitArray,
  )
}

pub type CommitRequest {
  CommitRequest(
    seq: Int,
    epoch: Int,
    manifest_rev: Int,
    manifest_hash: String,
    author_sub: String,
    records: List(CommitRecord),
    author_signature: BitArray,
  )
}

pub type ManifestUpdate {
  AutoJoin(next_manifest_hash: String, manifest_cbor: BitArray)
  RoleChange(
    target_sub: String,
    new_role: String,
    next_manifest_hash: String,
    manifest_cbor: BitArray,
  )
  RemoveMemberAndRekey(
    target_subs: List(String),
    promote_owner_sub: Option(String),
    next_epoch: Int,
    next_manifest_hash: String,
    manifest_cbor: BitArray,
  )
  RotateMemberKeys(
    target_sub: String,
    new_key_version: Int,
    new_recovery_pub: String,
    new_recovery_sign_pk: Option(BitArray),
    prev_recovery_sign_pk: BitArray,
    recovery_endorsement: BitArray,
    next_epoch: Int,
    next_manifest_hash: String,
    manifest_cbor: BitArray,
  )
}

pub type StoreError {
  NotFound
  KeysetExists(KeysetRecord)
  VersionConflict(String)
  EpochStale
  RekeyRequired
  ManifestConflict
  PinnedKeyMismatch(String)
  InvalidSignature
  Forbidden
  InvalidInput(String)
  OutcomeUnknown
  StorageUnavailable
}

pub fn keyset_path(sub: String) -> String {
  "v4/accounts/" <> v4_afk_auth.sub_key_hash(sub) <> "/keyset"
}

pub fn vault_head_path(vault_id: String) -> String {
  "v4/vaults/" <> vault_id <> "/head"
}

pub fn vault_manifest_entry_path(vault_id: String, entry_hash: String) -> String {
  "v4/vaults/" <> vault_id <> "/manifests/" <> entry_hash
}

pub fn vault_staged_manifest_path(vault_id: String, manifest_hash: String) -> String {
  "v4/vaults/" <> vault_id <> "/staged_manifests/" <> manifest_hash
}

pub fn vault_log_entry_path(vault_id: String, commit_hash: String) -> String {
  "v4/vaults/" <> vault_id <> "/log/" <> commit_hash
}

pub fn vault_snapshot_path(vault_id: String, snap_id: String) -> String {
  "v4/vaults/" <> vault_id <> "/snapshots/" <> snap_id
}

pub fn vault_blob_path(vault_id: String, digest: String) -> String {
  "v4/vaults/" <> vault_id <> "/blobs/" <> digest
}

pub fn org_vaults_path(org_id: String) -> String {
  "v4/org_vaults/" <> v4_afk_auth.sub_key_hash(org_id)
}

pub fn org_members_path(org_id: String) -> String {
  "v4/org_members/" <> v4_afk_auth.sub_key_hash(org_id)
}

fn version_key(item_id: String, field_key: String) -> String {
  item_id <> "/" <> field_key
}

fn map_put_error(err: port.StorageError) -> StoreError {
  case err {
    port.PreconditionFailed -> VersionConflict("cas_conflict")
    port.OutcomeUnknown(_) -> OutcomeUnknown
    port.NotFound -> NotFound
    _ -> StorageUnavailable
  }
}

/// Content-addressed immutable write that confirms bytes match on S3 409/412 and
/// retries when the colliding object has disappeared before read-back.
fn put_immutable_cas(storage: Storage, path: String, body: BitArray, attempts: Int) -> Result(Nil, StoreError) {
  case storage.put_if_none_match(path, body) {
    Ok(_) -> Ok(Nil)
    Error(port.PreconditionFailed) ->
      case storage.read_object(path) {
        Ok(obj) ->
          case v4_afk_auth.ct_equal(obj.bytes, body) {
            True -> Ok(Nil)
            False -> Error(VersionConflict("immutable_object_mismatch"))
          }
        Error(port.NotFound) if attempts > 1 ->
          put_immutable_cas(storage, path, body, attempts - 1)
        Error(err) -> Error(map_put_error(err))
      }
    Error(err) -> Error(map_put_error(err))
  }
}

pub fn valid_role(role: String) -> Bool {
  role == "owner" || role == "admin" || role == "member"
}

pub fn valid_member(m: Member) -> Bool {
  v4_afk_auth.valid_ident(m.sub)
  && valid_role(m.role)
  && v4_afk_auth.valid_hex(m.user_enc_pk_hash, 64)
  && v4_afk_auth.valid_hex(m.user_sign_pk_hash, 64)
  && v4_afk_auth.valid_hex(m.recovery_sign_pk_hash, 64)
  && bit_array.byte_size(m.user_sign_pk) == mldsa87_pk_bytes
  && v4_afk_auth.sha256_hex(m.user_sign_pk) == m.user_sign_pk_hash
}

fn is_canonical_x25519(raw: BitArray) -> Bool {
  case raw {
    <<b0:8, mid:bytes-size(30), b31:8>> ->
      case b31 < 128 {
        False -> False
        True ->
          case b31 == 127 && mid == <<255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255>> {
            True -> b0 < 237
            False -> True
          }
      }
    _ -> False
  }
}

/// Validates Monoid 24-word recovery public keys matching `wire.pion`.
pub fn valid_recovery_pub(pub_text: String) -> Bool {
  case pub_text {
    "x25519:" <> hex ->
      case v4_afk_auth.valid_hex(hex, 64) {
        False -> False
        True ->
          case bit_array.base16_decode(string.uppercase(hex)) {
            Ok(raw) -> is_canonical_x25519(raw)
            Error(_) -> False
          }
      }
    "x25519-mlkem768:" <> payload ->
      case string.length(pub_text) == 1638 {
        False -> False
        True ->
          case v4_afk_auth.b64url_decode(payload) {
            Ok(<<x_pub:bytes-size(32), _kem:bytes-size(1184)>>) -> is_canonical_x25519(x_pub)
            _ -> False
          }
      }
    _ -> False
  }
}

fn unique_member_subs(members: List(Member), seen: Dict(String, Nil)) -> Bool {
  case members {
    [] -> True
    [m, ..rest] ->
      case dict.has_key(seen, m.sub) {
        True -> False
        False -> unique_member_subs(rest, dict.insert(seen, m.sub, Nil))
      }
  }
}

fn unique_strings(items: List(String), seen: Dict(String, Nil)) -> Bool {
  case items {
    [] -> True
    [s, ..rest] ->
      case dict.has_key(seen, s) {
        True -> False
        False -> unique_strings(rest, dict.insert(seen, s, Nil))
      }
  }
}

fn member_has_sub(members: List(Member), sub: String) -> Bool {
  list.any(members, fn(m) { m.sub == sub })
}

// --- Strict deterministic CBOR parser with hard depth cap (P1-C) ---

type CborVal {
  CUint(Int)
  CBytes(BitArray)
  CText(String)
  CArray(List(CborVal))
  CNull
}

fn read_cbor_head(input: BitArray) -> Result(#(Int, Int, BitArray), Nil) {
  case input {
    <<major:size(3), value:size(5), rest:bytes>> if value < 24 -> Ok(#(major, value, rest))
    <<major:size(3), 24:size(5), value:size(8), rest:bytes>> if value >= 24 -> Ok(#(major, value, rest))
    <<major:size(3), 25:size(5), value:size(16), rest:bytes>> if value > 255 -> Ok(#(major, value, rest))
    <<major:size(3), 26:size(5), value:size(32), rest:bytes>> if value > 65_535 -> Ok(#(major, value, rest))
    <<major:size(3), 27:size(5), value:size(64), rest:bytes>> if value > 4_294_967_295 -> Ok(#(major, value, rest))
    _ -> Error(Nil)
  }
}

fn read_cbor_val(input: BitArray, depth: Int) -> Result(#(CborVal, BitArray), Nil) {
  case depth > max_cbor_depth {
    True -> Error(Nil)
    False ->
      case input {
        <<7:size(3), 22:size(5), rest:bytes>> -> Ok(#(CNull, rest))
        _ -> {
          use #(major, arg, rest) <- result.try(read_cbor_head(input))
          case major {
            0 -> Ok(#(CUint(arg), rest))
            2 ->
              case rest {
                <<value:bytes-size(arg), tail:bytes>> -> Ok(#(CBytes(value), tail))
                _ -> Error(Nil)
              }
            3 ->
              case rest {
                <<value:bytes-size(arg), tail:bytes>> ->
                  case bit_array.to_string(value) {
                    Ok(text) -> Ok(#(CText(text), tail))
                    Error(_) -> Error(Nil)
                  }
                _ -> Error(Nil)
              }
            4 ->
              case depth + 1 > max_cbor_depth {
                True -> Error(Nil)
                False -> read_cbor_array(rest, arg, depth + 1, [])
              }
            _ -> Error(Nil)
          }
        }
      }
  }
}

fn read_cbor_array(
  input: BitArray,
  count: Int,
  depth: Int,
  acc: List(CborVal),
) -> Result(#(CborVal, BitArray), Nil) {
  case count {
    0 -> Ok(#(CArray(list.reverse(acc)), input))
    n if n > 0 -> {
      use #(item, rest) <- result.try(read_cbor_val(input, depth))
      read_cbor_array(rest, n - 1, depth, [item, ..acc])
    }
    _ -> Error(Nil)
  }
}

fn read_cbor_exact(input: BitArray) -> Result(CborVal, Nil) {
  use #(val, tail) <- result.try(read_cbor_val(input, 0))
  case tail {
    <<>> -> Ok(val)
    _ -> Error(Nil)
  }
}

fn valid_hybrid_box(val: CborVal) -> Bool {
  case val {
    CArray([CBytes(resp_share), CBytes(nonce), CBytes(ct)]) ->
      bit_array.byte_size(resp_share) == hybrid_server_share_bytes
      && bit_array.byte_size(nonce) == 12
      && bit_array.byte_size(ct) >= 16
    _ -> False
  }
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

/// Exact deterministic CBOR matching `packages/profile4/src/account_keyset.pion`
/// `recovery_endorsement_body` (binds `user_enc_pk` — P2-G).
pub fn encode_recovery_endorsement_body(
  sub: String,
  key_version: Int,
  user_sign_pk: BitArray,
  user_enc_pk: BitArray,
  recovery_pub: String,
  recovery_sign_pk: BitArray,
) -> BitArray {
  bit_array.concat([
    cbor_head(4, 7),
    cbor_head(0, 4),
    cbor_text(sub),
    cbor_head(0, key_version),
    cbor_bytes(user_sign_pk),
    cbor_bytes(user_enc_pk),
    cbor_text(recovery_pub),
    cbor_bytes(recovery_sign_pk),
  ])
}

pub fn verify_recovery_endorsement(
  sub: String,
  key_version: Int,
  user_sign_pk: BitArray,
  user_enc_pk: BitArray,
  recovery_pub: String,
  recovery_sign_pk: BitArray,
  endorsement: BitArray,
  signing_recovery_pk: BitArray,
) -> Bool {
  bit_array.byte_size(endorsement) == mldsa87_sig_bytes
  && bit_array.byte_size(signing_recovery_pk) == mldsa87_pk_bytes
  && bit_array.byte_size(user_enc_pk) == hybrid_client_share_bytes
  && v4_afk_auth.mldsa87_verify_domain(
    signing_recovery_pk,
    <<recovery_endorse_ctx:utf8>>,
    encode_recovery_endorsement_body(sub, key_version, user_sign_pk, user_enc_pk, recovery_pub, recovery_sign_pk),
    endorsement,
  )
}

// --- AccountKeyset (full CBOR decode + recovery endorsement + jump catch-up) ---

// A current endorsement uses the original four-field encoding. Carried
// envelopes pin the version at which the root was sealed. A signer transfer
// also carries the previous recovery key's authorization.
fn recovery_trailer(
  tail: List(CborVal),
  key_version: Int,
) -> Result(#(Int, Option(BitArray)), StoreError) {
  case tail {
    [] -> Ok(#(key_version, None))
    [CUint(v)] if v >= 1 && v < key_version -> Ok(#(v, None))
    [CUint(v), CBytes(proof)] if v >= 1 && v <= key_version ->
      case bit_array.byte_size(proof) == mldsa87_sig_bytes {
        True -> Ok(#(v, Some(proof)))
        False -> Error(InvalidInput("invalid_keyset_transfer"))
      }
    _ -> Error(InvalidInput("invalid_keyset_endorsement"))
  }
}

pub fn decode_keyset_body(body_cbor: BitArray) -> Result(DecodedKeysetBody, StoreError) {
  use root <- result.try(read_cbor_exact(body_cbor) |> result.replace_error(InvalidInput("invalid_keyset_cbor")))
  case root {
    CArray([
      CUint(4),
      CText(sub),
      CUint(key_version),
      CBytes(user_enc_pk),
      CBytes(user_sign_pk),
      CArray([CText(recovery_pub), CText(sealed_root), CBytes(recovery_sign_pk), CBytes(recovery_endorsement), ..tail]),
      CArray(devices),
      CText(updated_by_device),
    ]) -> {
      use #(endorsed_key_version, transfer_authorization) <- result.try(recovery_trailer(tail, key_version))
      use _ <- result.try(validate_keyset_devices(devices, dict.new()))
      let end_len = bit_array.byte_size(recovery_endorsement)
      case
        v4_afk_auth.valid_ident(sub)
        && v4_afk_auth.valid_ident(updated_by_device)
        && key_version >= 1
        && bit_array.byte_size(user_enc_pk) == hybrid_client_share_bytes
        && bit_array.byte_size(user_sign_pk) == mldsa87_pk_bytes
        && bit_array.byte_size(recovery_sign_pk) == mldsa87_pk_bytes
        && { end_len == 0 || end_len == mldsa87_sig_bytes }
        && valid_recovery_pub(recovery_pub)
        && sealed_root != ""
        && !list.is_empty(devices)
      {
        True ->
          Ok(DecodedKeysetBody(
            sub:, key_version:, user_enc_pk:, user_sign_pk:, recovery_pub:,
            sealed_root:, recovery_sign_pk:, recovery_endorsement:, endorsed_key_version:, transfer_authorization:,
            device_count: list.length(devices), updated_by_device:,
          ))
        False -> Error(InvalidInput("invalid_keyset_cbor"))
      }
    }
    _ -> Error(InvalidInput("invalid_keyset_cbor"))
  }
}

fn validate_keyset_devices(devices: List(CborVal), seen: Dict(String, Nil)) -> Result(Nil, StoreError) {
  case devices {
    [] -> Ok(Nil)
    [CArray([CText(dev_id), CText(enc_hash), boxed]), ..rest] ->
      case
        v4_afk_auth.valid_ident(dev_id)
        && v4_afk_auth.valid_hex(enc_hash, 64)
        && valid_hybrid_box(boxed)
        && !dict.has_key(seen, dev_id)
      {
        True -> validate_keyset_devices(rest, dict.insert(seen, dev_id, Nil))
        False -> Error(InvalidInput("invalid_keyset_device"))
      }
    _ -> Error(InvalidInput("invalid_keyset_device"))
  }
}

pub fn encode_keyset(ks: KeysetRecord) -> BitArray {
  json.object([
    #("sub", json.string(ks.sub)),
    #("key_version", json.int(ks.key_version)),
    #("user_sign_pk", json.string(v4_afk_auth.b64url_encode(ks.user_sign_pk))),
    #("recovery_pub", json.string(ks.recovery_pub)),
    #("body_cbor", json.string(v4_afk_auth.b64url_encode(ks.body_cbor))),
    #("signature", json.string(v4_afk_auth.b64url_encode(ks.signature))),
  ])
  |> json.to_string
  |> bit_array.from_string
}

pub fn keyset_summary_json(ks: KeysetRecord) -> Json {
  json.object([
    #("sub", json.string(ks.sub)),
    #("key_version", json.int(ks.key_version)),
    #("recovery_pub", json.string(ks.recovery_pub)),
    #("body_cbor", json.string(v4_afk_auth.b64url_encode(ks.body_cbor))),
    #("signature", json.string(v4_afk_auth.b64url_encode(ks.signature))),
  ])
}

pub fn decode_keyset(raw: BitArray) -> Result(KeysetRecord, StoreError) {
  use text <- result.try(bit_array.to_string(raw) |> result.replace_error(InvalidInput("invalid_keyset")))
  let decoder = {
    use sub <- decode.field("sub", decode.string)
    use key_version <- decode.field("key_version", decode.int)
    use sign_pk_b64 <- decode.field("user_sign_pk", decode.string)
    use recovery_pub <- decode.field("recovery_pub", decode.string)
    use body_b64 <- decode.field("body_cbor", decode.string)
    use sig_b64 <- decode.field("signature", decode.string)
    decode.success(#(sub, key_version, sign_pk_b64, recovery_pub, body_b64, sig_b64))
  }
  use #(sub, key_version, sign_pk_b64, recovery_pub, body_b64, sig_b64) <- result.try(
    json.parse(text, decoder) |> result.replace_error(InvalidInput("invalid_keyset")),
  )
  use user_sign_pk <- result.try(
    v4_afk_auth.b64url_decode(sign_pk_b64) |> result.replace_error(InvalidInput("invalid_sign_pk")),
  )
  use body_cbor <- result.try(
    v4_afk_auth.b64url_decode(body_b64) |> result.replace_error(InvalidInput("invalid_body_cbor")),
  )
  use signature <- result.try(
    v4_afk_auth.b64url_decode(sig_b64) |> result.replace_error(InvalidInput("invalid_signature")),
  )
  case
    v4_afk_auth.valid_ident(sub)
    && key_version >= 1
    && bit_array.byte_size(user_sign_pk) == mldsa87_pk_bytes
    && bit_array.byte_size(signature) == mldsa87_sig_bytes
    && valid_recovery_pub(recovery_pub)
    && bit_array.byte_size(body_cbor) > 0
  {
    True -> Ok(KeysetRecord(sub:, key_version:, user_sign_pk:, recovery_pub:, body_cbor:, signature:))
    False -> Error(InvalidInput("invalid_keyset"))
  }
}

pub fn verify_keyset_signature(ks: KeysetRecord) -> Result(DecodedKeysetBody, StoreError) {
  use body <- result.try(decode_keyset_body(ks.body_cbor) |> result.replace_error(InvalidSignature))
  case
    bit_array.byte_size(ks.user_sign_pk) == mldsa87_pk_bytes
    && bit_array.byte_size(ks.signature) == mldsa87_sig_bytes
    && body.sub == ks.sub
    && body.key_version == ks.key_version
    && body.recovery_pub == ks.recovery_pub
    && v4_afk_auth.ct_equal(body.user_sign_pk, ks.user_sign_pk)
    && v4_afk_auth.mldsa87_verify_domain(
      ks.user_sign_pk,
      <<keyset_sign_ctx:utf8>>,
      ks.body_cbor,
      ks.signature,
    )
    && verify_recovery_endorsement(
      body.sub, body.endorsed_key_version, body.user_sign_pk, body.user_enc_pk,
      body.recovery_pub, body.recovery_sign_pk, body.recovery_endorsement, body.recovery_sign_pk,
    )
  {
    True -> Ok(body)
    False -> Error(InvalidSignature)
  }
}

pub fn read_keyset(storage: Storage, sub: String) -> Result(#(KeysetRecord, String), StoreError) {
  use obj <- result.try(storage.read_object(keyset_path(sub)) |> result.map_error(map_put_error))
  use ks <- result.map(decode_keyset(obj.bytes))
  #(ks, obj.etag)
}

pub fn create_keyset(storage: Storage, ks: KeysetRecord) -> Result(String, StoreError) {
  case ks.key_version == 1 {
    False -> Error(InvalidInput("initial_key_version_must_be_1"))
    True -> {
      use _ <- result.try(verify_keyset_signature(ks))
      case storage.put_if_none_match(keyset_path(ks.sub), encode_keyset(ks)) {
        Ok(etag) -> Ok(etag)
        Error(port.PreconditionFailed) ->
          case read_keyset(storage, ks.sub) {
            Ok(#(winner, _)) -> Error(KeysetExists(winner))
            Error(err) -> Error(err)
          }
        Error(err) -> Error(map_put_error(err))
      }
    }
  }
}

// The self-endorsement was verified above. Only an adjacent device edit can
// carry a prior envelope. Signer changes additionally need the old signature.
fn keyset_authorized(prev: DecodedKeysetBody, next: DecodedKeysetBody) -> Bool {
  let same_signer = v4_afk_auth.ct_equal(next.recovery_sign_pk, prev.recovery_sign_pk)
  case next.endorsed_key_version == next.key_version {
    False ->
      next.key_version == prev.key_version + 1
      && v4_afk_auth.ct_equal(next.user_sign_pk, prev.user_sign_pk)
      && v4_afk_auth.ct_equal(next.user_enc_pk, prev.user_enc_pk)
      && same_signer
      && next.recovery_pub == prev.recovery_pub
      && next.endorsed_key_version == prev.endorsed_key_version
      && next.sealed_root == prev.sealed_root
      && v4_afk_auth.ct_equal(next.recovery_endorsement, prev.recovery_endorsement)
      && next.transfer_authorization == prev.transfer_authorization
    True ->
      case same_signer, next.transfer_authorization {
        True, _ -> True
        False, None -> False
        False, Some(proof) ->
          verify_recovery_endorsement(
            next.sub, next.key_version, next.user_sign_pk, next.user_enc_pk,
            next.recovery_pub, next.recovery_sign_pk, proof, prev.recovery_sign_pk,
          )
      }
  }
}

pub fn update_keyset(
  storage: Storage,
  expected_etag: String,
  ks: KeysetRecord,
) -> Result(String, StoreError) {
  use next_body <- result.try(verify_keyset_signature(ks))
  use #(current, actual_etag) <- result.try(read_keyset(storage, ks.sub))
  use prev_body <- result.try(decode_keyset_body(current.body_cbor))
  case actual_etag == expected_etag {
    False -> Error(VersionConflict("etag_mismatch"))
    True ->
      case ks.sub == current.sub && ks.key_version > current.key_version {
        False -> Error(VersionConflict("key_version_conflict"))
        True ->
          case keyset_authorized(prev_body, next_body) {
            False -> Error(InvalidSignature)
            True ->
              storage.put_if_match(keyset_path(ks.sub), expected_etag, encode_keyset(ks))
              |> result.map_error(map_put_error)
          }
      }
  }
}

// --- VaultManifest strict deterministic CBOR decoding ---

pub fn decode_manifest_cbor(mcbor: BitArray) -> Result(DecodedManifest, StoreError) {
  use root <- result.try(read_cbor_exact(mcbor) |> result.replace_error(InvalidInput("invalid_manifest_cbor")))
  case root {
    CArray([
      CUint(4),
      CText("droppass/p4-manifest/v4"),
      CText(vault_nonce),
      org_val,
      CUint(manifest_rev),
      CUint(key_epoch),
      CText(creator_sub),
      CArray(raw_members),
      CArray(raw_keys),
    ]) -> {
      use org_id <- result.try(case org_val {
        CNull -> Ok(None)
        CText(o) ->
          case v4_afk_auth.valid_ident(o) {
            True -> Ok(Some(o))
            False -> Error(InvalidInput("invalid_manifest_org"))
          }
        _ -> Error(InvalidInput("invalid_manifest_org"))
      })
      use #(members, full_members) <- result.try(parse_manifest_members(raw_members, [], []))
      use keys <- result.try(parse_manifest_keys(raw_keys, key_epoch, members, dict.new(), []))
      let has_owner = list.any(members, fn(m) { m.role == "owner" })
      let all_have_current_key =
        list.all(members, fn(m) {
          list.any(keys, fn(pair) { pair.0 == m.sub && pair.1 == key_epoch })
        })
      case
        v4_afk_auth.valid_hex(vault_nonce, 32)
        && manifest_rev >= 1
        && key_epoch >= 1
        && v4_afk_auth.valid_ident(creator_sub)
        && !list.is_empty(members)
        && unique_member_subs(members, dict.new())
        && has_owner
        && all_have_current_key
      {
        False -> Error(InvalidInput("invalid_manifest_cbor"))
        True -> {
          let genesis_bytes =
            encode_manifest_genesis_bytes(vault_nonce, org_id, manifest_rev, key_epoch, creator_sub, raw_members)
          let genesis_vault_id = string.slice(v4_afk_auth.sha256_hex(genesis_bytes), 0, 32)
          Ok(DecodedManifest(
            vault_nonce:, org_id:, manifest_rev:, key_epoch:, creator_sub:,
            members:, full_members:, epoch_key_subs: keys, genesis_vault_id:,
          ))
        }
      }
    }
    _ -> Error(InvalidInput("invalid_manifest_cbor"))
  }
}

fn parse_manifest_members(
  items: List(CborVal),
  acc: List(Member),
  full_acc: List(DirectoryMember),
) -> Result(#(List(Member), List(DirectoryMember)), StoreError) {
  case items {
    [] -> Ok(#(list.reverse(acc), list.reverse(full_acc)))
    [
      CArray([
        CText(sub),
        CText(role),
        CBytes(enc_pk),
        CBytes(sign_pk),
        CText(enc_hash),
        CText(sign_hash),
        CText(rec_hash),
      ]),
      ..rest
    ] -> {
      let ok =
        v4_afk_auth.valid_ident(sub)
        && valid_role(role)
        && bit_array.byte_size(enc_pk) == hybrid_client_share_bytes
        && bit_array.byte_size(sign_pk) == mldsa87_pk_bytes
        && v4_afk_auth.sha256_hex(enc_pk) == enc_hash
        && v4_afk_auth.sha256_hex(sign_pk) == sign_hash
        && v4_afk_auth.valid_hex(rec_hash, 64)
      case ok {
        False -> Error(InvalidInput("invalid_manifest_member"))
        True -> {
          let m = Member(
            sub:, role:, user_enc_pk_hash: enc_hash, user_sign_pk_hash: sign_hash,
            recovery_sign_pk_hash: rec_hash, user_sign_pk: sign_pk,
          )
          let dm = DirectoryMember(
            sub:, role:, user_enc_pk: enc_pk, user_sign_pk: sign_pk,
            user_enc_pk_hash: enc_hash, user_sign_pk_hash: sign_hash,
            recovery_sign_pk_hash: rec_hash, key_version: 1,
          )
          parse_manifest_members(rest, [m, ..acc], [dm, ..full_acc])
        }
      }
    }
    _ -> Error(InvalidInput("invalid_manifest_member"))
  }
}

fn parse_manifest_keys(
  items: List(CborVal),
  max_epoch: Int,
  members: List(Member),
  seen: Dict(String, Nil),
  acc: List(#(String, Int)),
) -> Result(List(#(String, Int)), StoreError) {
  case items {
    [] -> Ok(list.reverse(acc))
    [CArray([CText(sub), CUint(epoch), boxed]), ..rest] -> {
      let k = sub <> "#" <> int.to_string(epoch)
      case
        epoch >= 1
        && epoch <= max_epoch
        && member_has_sub(members, sub)
        && !dict.has_key(seen, k)
        && valid_hybrid_box(boxed)
      {
        False -> Error(InvalidInput("invalid_manifest_epoch_key"))
        True -> parse_manifest_keys(rest, max_epoch, members, dict.insert(seen, k, Nil), [#(sub, epoch), ..acc])
      }
    }
    _ -> Error(InvalidInput("invalid_manifest_epoch_key"))
  }
}

fn encode_manifest_genesis_bytes(
  vault_nonce: String,
  org_id: Option(String),
  manifest_rev: Int,
  key_epoch: Int,
  creator_sub: String,
  raw_members: List(CborVal),
) -> BitArray {
  let org_cbor = case org_id {
    None -> <<0xf6>>
    Some(o) -> cbor_text(o)
  }
  let members_cbor =
    list.fold(raw_members, cbor_head(4, list.length(raw_members)), fn(acc, item) {
      case item {
        CArray([
          CText(sub),
          CText(role),
          CBytes(enc_pk),
          CBytes(sign_pk),
          CText(enc_hash),
          CText(sign_hash),
          CText(rec_hash),
        ]) ->
          bit_array.concat([
            acc,
            cbor_head(4, 7),
            cbor_text(sub),
            cbor_text(role),
            cbor_bytes(enc_pk),
            cbor_bytes(sign_pk),
            cbor_text(enc_hash),
            cbor_text(sign_hash),
            cbor_text(rec_hash),
          ])
        _ -> acc
      }
    })
  bit_array.concat([
    cbor_head(4, 9),
    cbor_head(0, 4),
    cbor_text(manifest_sign_ctx),
    cbor_text(vault_nonce),
    org_cbor,
    cbor_head(0, manifest_rev),
    cbor_head(0, key_epoch),
    cbor_text(creator_sub),
    members_cbor,
    cbor_head(4, 0),
  ])
}

// --- Vault Head, Content-Addressed Manifests & Logs, Snapshots, Blobs ---

fn member_json(m: Member) -> Json {
  json.object([
    #("sub", json.string(m.sub)),
    #("role", json.string(m.role)),
    #("user_enc_pk_hash", json.string(m.user_enc_pk_hash)),
    #("user_sign_pk_hash", json.string(m.user_sign_pk_hash)),
    #("recovery_sign_pk_hash", json.string(m.recovery_sign_pk_hash)),
    #("user_sign_pk", json.string(v4_afk_auth.b64url_encode(m.user_sign_pk))),
  ])
}

pub fn rotation_proof_json(proof: RotationProofRecord) -> Json {
  json.object([
    #("target_sub", json.string(proof.target_sub)),
    #("key_version", json.int(proof.key_version)),
    #("new_recovery_pub", json.string(proof.new_recovery_pub)),
    #("new_recovery_sign_pk", json.string(v4_afk_auth.b64url_encode(proof.new_recovery_sign_pk))),
    #("prev_recovery_sign_pk", json.string(v4_afk_auth.b64url_encode(proof.prev_recovery_sign_pk))),
    #("recovery_endorsement", json.string(v4_afk_auth.b64url_encode(proof.recovery_endorsement))),
  ])
}

fn rotation_proof_decoder() -> Decoder(RotationProofRecord) {
  use target_sub <- decode.field("target_sub", decode.string)
  use key_version <- decode.field("key_version", decode.int)
  use new_recovery_pub <- decode.field("new_recovery_pub", decode.string)
  use new_rec_b64 <- decode.field("new_recovery_sign_pk", decode.string)
  use prev_rec_b64 <- decode.field("prev_recovery_sign_pk", decode.string)
  use end_b64 <- decode.field("recovery_endorsement", decode.string)
  case
    v4_afk_auth.b64url_decode(new_rec_b64),
    v4_afk_auth.b64url_decode(prev_rec_b64),
    v4_afk_auth.b64url_decode(end_b64)
  {
    Ok(new_recovery_sign_pk), Ok(prev_recovery_sign_pk), Ok(recovery_endorsement) ->
      decode.success(RotationProofRecord(
        target_sub:, key_version:, new_recovery_pub:,
        new_recovery_sign_pk:, prev_recovery_sign_pk:, recovery_endorsement:,
      ))
    _, _, _ ->
      decode.failure(RotationProofRecord("", 0, "", <<>>, <<>>, <<>>), "invalid_rotation_proof")
  }
}

pub fn directory_json(dir: VaultDirectory) -> Json {
  json.object([
    #("vault_id", json.string(dir.vault_id)),
    #("manifest_rev", json.int(dir.manifest_rev)),
    #("epoch", json.int(dir.epoch)),
    #("succession", json.bool(dir.succession)),
    #(
      "members",
      json.array(dir.members, fn(m) {
        json.object([
          #("sub", json.string(m.sub)),
          #("role", json.string(m.role)),
          #("key_version", json.int(m.key_version)),
          #("user_enc_pk", json.string(v4_afk_auth.b64url_encode(m.user_enc_pk))),
          #("user_sign_pk", json.string(v4_afk_auth.b64url_encode(m.user_sign_pk))),
          #("user_enc_pk_hash", json.string(m.user_enc_pk_hash)),
          #("user_sign_pk_hash", json.string(m.user_sign_pk_hash)),
          #("recovery_sign_pk_hash", json.string(m.recovery_sign_pk_hash)),
        ])
      }),
    ),
    #(
      "rotation_proof",
      case dir.rotation_proof {
        Some(p) -> rotation_proof_json(p)
        None -> json.null()
      },
    ),
  ])
}

fn member_decoder() -> Decoder(Member) {
  use sub <- decode.field("sub", decode.string)
  use role <- decode.field("role", decode.string)
  use enc_hash <- decode.field("user_enc_pk_hash", decode.string)
  use sign_hash <- decode.field("user_sign_pk_hash", decode.string)
  use rec_hash <- decode.field("recovery_sign_pk_hash", decode.string)
  use sign_b64 <- decode.field("user_sign_pk", decode.string)
  case v4_afk_auth.b64url_decode(sign_b64) {
    Ok(pk) -> {
      let member = Member(
        sub:, role:, user_enc_pk_hash: enc_hash, user_sign_pk_hash: sign_hash,
        recovery_sign_pk_hash: rec_hash, user_sign_pk: pk,
      )
      case valid_member(member) {
        True -> decode.success(member)
        False -> decode.failure(member, "invalid_member")
      }
    }
    Error(_) -> decode.failure(Member("", "", "", "", "", <<>>), "invalid_member_pk")
  }
}

fn pin_decoder() -> Decoder(MemberPin) {
  use enc_pk_hash <- decode.field("enc_pk_hash", decode.string)
  use sign_pk_hash <- decode.field("sign_pk_hash", decode.string)
  use recovery_sign_pk_hash <- decode.field("recovery_sign_pk_hash", decode.string)
  decode.success(MemberPin(enc_pk_hash:, sign_pk_hash:, recovery_sign_pk_hash:))
}

fn int_map_json(m: Dict(Int, String)) -> Json {
  json.object(list.map(dict.to_list(m), fn(row) { #(int.to_string(row.0), json.string(row.1)) }))
}

fn decode_int_map(raw: Dict(String, String)) -> Dict(Int, String) {
  dict.fold(raw, dict.new(), fn(acc, k, v) {
    case int.parse(k) {
      Ok(i) -> dict.insert(acc, i, v)
      Error(_) -> acc
    }
  })
}

fn trim_int_map(m: Dict(Int, String), limit: Int, keep_key_one: Bool) -> Dict(Int, String) {
  let pairs =
    dict.to_list(m)
    |> list.sort(fn(a, b) { int.compare(b.0, a.0) })
  let kept = list.take(pairs, limit)
  let base = dict.from_list(kept)
  case keep_key_one, dict.get(m, 1) {
    True, Ok(v) -> dict.insert(base, 1, v)
    _, _ -> base
  }
}

pub fn head_json(head: VaultHead) -> Json {
  json.object([
    #("v", json.int(4)),
    #("vault_id", json.string(head.vault_id)),
    #("vault_nonce", json.string(head.vault_nonce)),
    #("creator_sub", json.string(head.creator_sub)),
    #("seq", json.int(head.seq)),
    #("epoch", json.int(head.epoch)),
    #("manifest_rev", json.int(head.manifest_rev)),
    #("manifest_hash", json.string(head.manifest_hash)),
    #("generation", json.string(head.generation)),
    #("org_id", case head.org_id {
      Some(o) -> json.string(o)
      None -> json.null()
    }),
    #("rekey_pending", json.bool(head.rekey_pending)),
    #("members", json.array(head.members, member_json)),
    #("removed_members", json.array(head.removed_members, json.string)),
    #("pending_removals", json.array(head.pending_removals, json.string)),
    #(
      "pinned_keys",
      json.object(
        list.map(dict.to_list(head.pinned_keys), fn(row) {
          #(
            row.0,
            json.object([
              #("enc_pk_hash", json.string(row.1.enc_pk_hash)),
              #("sign_pk_hash", json.string(row.1.sign_pk_hash)),
              #("recovery_sign_pk_hash", json.string(row.1.recovery_sign_pk_hash)),
            ]),
          )
        }),
      ),
    ),
    #(
      "member_key_versions",
      json.object(list.map(dict.to_list(head.member_key_versions), fn(row) { #(row.0, json.int(row.1)) })),
    ),
    #("manifest_refs", int_map_json(trim_int_map(head.manifest_refs, max_head_manifest_refs, True))),
    #("log_refs", int_map_json(trim_int_map(head.log_refs, max_head_log_refs, False))),
    #(
      "versions",
      json.object(list.map(dict.to_list(head.versions), fn(row) { #(row.0, json.int(row.1)) })),
    ),
  ])
}

pub fn encode_head(head: VaultHead) -> BitArray {
  head_json(head) |> json.to_string |> bit_array.from_string
}

fn encode_head_checked(head: VaultHead) -> Result(BitArray, StoreError) {
  let bytes = encode_head(head)
  case bit_array.byte_size(bytes) <= max_head_bytes {
    True -> Ok(bytes)
    False -> Error(InvalidInput("head_too_large"))
  }
}

pub fn decode_head(raw: BitArray) -> Result(VaultHead, StoreError) {
  use text <- result.try(bit_array.to_string(raw) |> result.replace_error(InvalidInput("invalid_head")))
  let decoder = {
    use v <- decode.field("v", decode.int)
    use vault_id <- decode.field("vault_id", decode.string)
    use vault_nonce <- decode.optional_field("vault_nonce", "", decode.string)
    use creator_sub <- decode.optional_field("creator_sub", "", decode.string)
    use seq <- decode.field("seq", decode.int)
    use epoch <- decode.field("epoch", decode.int)
    use manifest_rev <- decode.field("manifest_rev", decode.int)
    use manifest_hash <- decode.field("manifest_hash", decode.string)
    use generation <- decode.field("generation", decode.string)
    use org_id <- decode.field("org_id", decode.optional(decode.string))
    use rekey_pending <- decode.field("rekey_pending", decode.bool)
    use members <- decode.field("members", decode.list(member_decoder()))
    use removed_members <- decode.field("removed_members", decode.list(decode.string))
    use pending_removals <- decode.optional_field("pending_removals", [], decode.list(decode.string))
    use pinned_keys <- decode.optional_field("pinned_keys", dict.new(), decode.dict(decode.string, pin_decoder()))
    use member_key_versions <- decode.optional_field("member_key_versions", dict.new(), decode.dict(decode.string, decode.int))
    use manifest_refs_raw <- decode.optional_field("manifest_refs", dict.new(), decode.dict(decode.string, decode.string))
    use log_refs_raw <- decode.optional_field("log_refs", dict.new(), decode.dict(decode.string, decode.string))
    use versions <- decode.field("versions", decode.dict(decode.string, decode.int))
    case v == 4 && v4_afk_auth.valid_hex(vault_id, 32) && v4_afk_auth.valid_hex(manifest_hash, 64) {
      True ->
        decode.success(VaultHead(
          vault_id:, vault_nonce:, creator_sub:, seq:, epoch:, manifest_rev:, manifest_hash:, generation:,
          org_id:, rekey_pending:, members:, removed_members:, pending_removals:,
          pinned_keys:, member_key_versions:,
          manifest_refs: decode_int_map(manifest_refs_raw),
          log_refs: decode_int_map(log_refs_raw),
          versions:,
        ))
      False ->
        decode.failure(
          VaultHead("", "", "", 0, 0, 0, "", "", None, False, [], [], [], dict.new(), dict.new(), dict.new(), dict.new(), dict.new()),
          "invalid_head",
        )
    }
  }
  json.parse(text, decoder) |> result.replace_error(InvalidInput("invalid_head"))
}

fn encode_manifest_entry(entry: ManifestEntry) -> BitArray {
  json.object([
    #("manifest_cbor", json.string(v4_afk_auth.b64url_encode(entry.manifest_cbor))),
    #("author_sub", json.string(entry.author_sub)),
    #("author_signature", json.string(v4_afk_auth.b64url_encode(entry.author_signature))),
    #("succession", json.bool(entry.succession)),
    #(
      "rotation_proof",
      case entry.rotation_proof {
        Some(p) -> rotation_proof_json(p)
        None -> json.null()
      },
    ),
  ])
  |> json.to_string
  |> bit_array.from_string
}

fn decode_manifest_entry(raw: BitArray) -> Result(ManifestEntry, StoreError) {
  use text <- result.try(bit_array.to_string(raw) |> result.replace_error(InvalidInput("invalid_manifest_entry")))
  let decoder = {
    use cbor_b64 <- decode.field("manifest_cbor", decode.string)
    use author_sub <- decode.field("author_sub", decode.string)
    use sig_b64 <- decode.field("author_signature", decode.string)
    use succession <- decode.optional_field("succession", False, decode.bool)
    use rotation_proof <- decode.optional_field("rotation_proof", None, decode.optional(rotation_proof_decoder()))
    decode.success(#(cbor_b64, author_sub, sig_b64, succession, rotation_proof))
  }
  use #(cbor_b64, author_sub, sig_b64, succession, rotation_proof) <- result.try(
    json.parse(text, decoder) |> result.replace_error(InvalidInput("invalid_manifest_entry")),
  )
  use mcbor <- result.try(v4_afk_auth.b64url_decode(cbor_b64) |> result.replace_error(InvalidInput("invalid_manifest_entry")))
  use sig <- result.try(v4_afk_auth.b64url_decode(sig_b64) |> result.replace_error(InvalidInput("invalid_manifest_entry")))
  Ok(ManifestEntry(manifest_cbor: mcbor, author_sub:, author_signature: sig, succession:, rotation_proof:))
}

pub fn read_head(storage: Storage, vault_id: String) -> Result(#(VaultHead, String), StoreError) {
  case v4_afk_auth.valid_hex(vault_id, 32) {
    False -> Error(InvalidInput("invalid_vault_id"))
    True -> {
      use obj <- result.try(storage.read_object(vault_head_path(vault_id)) |> result.map_error(map_put_error))
      use head <- result.try(decode_head(obj.bytes))
      case head.vault_id == vault_id {
        True -> Ok(#(head, obj.etag))
        False -> Error(StorageUnavailable)
      }
    }
  }
}

/// Resolve exactly one immutable entry in the same head used for authorization.
/// The manifest reference hashes the stored entry, including the signature.
fn read_referenced(
  storage: Storage,
  vault_id: String,
  index: Int,
  high: Int,
  refs: Dict(Int, String),
  path: fn(String, String) -> String,
) -> Result(BitArray, StoreError) {
  case index < 1 || index > high {
    True -> Error(NotFound)
    False -> {
      use digest <- result.try(dict.get(refs, index) |> result.replace_error(NotFound))
      case v4_afk_auth.valid_hex(digest, 64) {
        False -> Error(StorageUnavailable)
        True -> {
          use obj <- result.try(storage.read_object(path(vault_id, digest)) |> result.map_error(map_put_error))
          case v4_afk_auth.sha256_hex(obj.bytes) == digest {
            True -> Ok(obj.bytes)
            False -> Error(StorageUnavailable)
          }
        }
      }
    }
  }
}

pub fn read_manifest_at(storage: Storage, head: VaultHead, rev: Int) -> Result(ManifestEntry, StoreError) {
  use bytes <- result.try(read_referenced(
    storage, head.vault_id, rev, head.manifest_rev, head.manifest_refs, vault_manifest_entry_path,
  ))
  decode_manifest_entry(bytes)
}

pub fn read_manifest(storage: Storage, vault_id: String, rev: Int) -> Result(ManifestEntry, StoreError) {
  case v4_afk_auth.valid_hex(vault_id, 32) && rev >= 1 {
    False -> Error(InvalidInput("invalid_manifest_ref"))
    True -> {
      use #(head, _) <- result.try(read_head(storage, vault_id))
      read_manifest_at(storage, head, rev)
    }
  }
}

pub fn read_vault_directory(storage: Storage, vault_id: String) -> Result(VaultDirectory, StoreError) {
  use #(head, _) <- result.try(read_head(storage, vault_id))
  read_vault_directory_at(storage, head)
}

/// Resolve both the directory and the member key versions at one revision.
pub fn read_vault_directory_at(storage: Storage, head: VaultHead) -> Result(VaultDirectory, StoreError) {
  let vault_id = head.vault_id
  use entry <- result.try(read_manifest_at(storage, head, head.manifest_rev))
  use decoded <- result.map(decode_manifest_cbor(entry.manifest_cbor))
  let members =
    list.map(decoded.full_members, fn(dm) {
      let kv = dict.get(head.member_key_versions, dm.sub) |> result.unwrap(1)
      DirectoryMember(..dm, key_version: kv)
    })
  VaultDirectory(
    vault_id:, manifest_rev: head.manifest_rev, epoch: head.epoch,
    succession: entry.succession, members:, rotation_proof: entry.rotation_proof,
  )
}

pub fn read_log_at(storage: Storage, head: VaultHead, seq: Int) -> Result(BitArray, StoreError) {
  read_referenced(storage, head.vault_id, seq, head.seq, head.log_refs, vault_log_entry_path)
}

pub fn read_log(storage: Storage, vault_id: String, seq: Int) -> Result(BitArray, StoreError) {
  case v4_afk_auth.valid_hex(vault_id, 32) && seq >= 1 {
    False -> Error(InvalidInput("invalid_seq"))
    True -> {
      use #(head, _) <- result.try(read_head(storage, vault_id))
      read_log_at(storage, head, seq)
    }
  }
}

/// Stages a large signed manifest CBOR (e.g. 38+ members > 256 KiB) under its content hash.
pub fn stage_manifest(storage: Storage, vault_id: String, mcbor: BitArray) -> Result(String, StoreError) {
  case v4_afk_auth.valid_hex(vault_id, 32) {
    False -> Error(InvalidInput("invalid_vault_id"))
    True -> {
      use _ <- result.try(decode_manifest_cbor(mcbor))
      let digest = v4_afk_auth.sha256_hex(mcbor)
      use _ <- result.map(put_immutable_cas(storage, vault_staged_manifest_path(vault_id, digest), mcbor, max_index_cas_retries))
      digest
    }
  }
}

pub fn read_staged_manifest(storage: Storage, vault_id: String, digest: String) -> Result(BitArray, StoreError) {
  case v4_afk_auth.valid_hex(vault_id, 32) && v4_afk_auth.valid_hex(digest, 64) {
    False -> Error(InvalidInput("invalid_manifest_hash"))
    True -> {
      use obj <- result.try(
        storage.read_object(vault_staged_manifest_path(vault_id, digest))
        |> result.map_error(map_put_error),
      )
      case v4_afk_auth.sha256_hex(obj.bytes) == digest {
        True -> Ok(obj.bytes)
        False -> Error(InvalidInput("staged_manifest_corrupt"))
      }
    }
  }
}

fn pins_from_members(members: List(Member)) -> Dict(String, MemberPin) {
  list.fold(members, dict.new(), fn(acc, m) {
    dict.insert(acc, m.sub, MemberPin(m.user_enc_pk_hash, m.user_sign_pk_hash, m.recovery_sign_pk_hash))
  })
}

fn key_versions_from_members(members: List(Member)) -> Dict(String, Int) {
  list.fold(members, dict.new(), fn(acc, m) { dict.insert(acc, m.sub, 1) })
}

// --- Organization membership & vault indexes (P1-G) ---

pub fn add_org_member(storage: Storage, org_id: String, sub: String) -> Result(Nil, StoreError) {
  case v4_afk_auth.valid_ident(org_id) && v4_afk_auth.valid_ident(sub) {
    False -> Error(InvalidInput("invalid_org_member"))
    True -> update_string_set_add(storage, org_members_path(org_id), sub, max_index_cas_retries)
  }
}

pub fn remove_org_member(storage: Storage, org_id: String, sub: String) -> Result(Nil, StoreError) {
  case v4_afk_auth.valid_ident(org_id) && v4_afk_auth.valid_ident(sub) {
    False -> Error(InvalidInput("invalid_org_member"))
    True -> update_string_set_remove(storage, org_members_path(org_id), sub, max_index_cas_retries)
  }
}

pub fn is_org_member(storage: Storage, org_id: String, sub: String) -> Result(Bool, StoreError) {
  case storage.read_object(org_members_path(org_id)) {
    Error(port.NotFound) -> Ok(False)
    Error(err) -> Error(map_put_error(err))
    Ok(obj) ->
      decode_string_set(obj.bytes)
      |> result.map(fn(ids) { list.contains(ids, sub) })
  }
}

fn decode_string_set(raw: BitArray) -> Result(List(String), StoreError) {
  bit_array.to_string(raw)
  |> result.replace_error(InvalidInput("invalid_index"))
  |> result.try(fn(t) {
    json.parse(t, decode.list(decode.string))
    |> result.replace_error(InvalidInput("invalid_index"))
  })
}

fn update_string_set_add(storage: Storage, path: String, item: String, attempts: Int) -> Result(Nil, StoreError) {
  case storage.read_object(path) {
    Error(port.NotFound) -> {
      let body = json.array([item], json.string) |> json.to_string |> bit_array.from_string
      case storage.put_if_none_match(path, body) {
        Ok(_) -> Ok(Nil)
        Error(port.PreconditionFailed) if attempts > 1 ->
          update_string_set_add(storage, path, item, attempts - 1)
        Error(err) -> Error(map_put_error(err))
      }
    }
    Ok(obj) -> {
      use ids <- result.try(decode_string_set(obj.bytes))
      case list.contains(ids, item) {
        True -> Ok(Nil)
        False -> {
          let body = json.array([item, ..ids], json.string) |> json.to_string |> bit_array.from_string
          case storage.put_if_match(path, obj.etag, body) {
            Ok(_) -> Ok(Nil)
            Error(port.PreconditionFailed) if attempts > 1 ->
              update_string_set_add(storage, path, item, attempts - 1)
            Error(err) -> Error(map_put_error(err))
          }
        }
      }
    }
    Error(err) -> Error(map_put_error(err))
  }
}

fn update_string_set_remove(storage: Storage, path: String, item: String, attempts: Int) -> Result(Nil, StoreError) {
  case storage.read_object(path) {
    Error(port.NotFound) -> Ok(Nil)
    Ok(obj) -> {
      use ids <- result.try(decode_string_set(obj.bytes))
      case list.contains(ids, item) {
        False -> Ok(Nil)
        True -> {
          let next = list.filter(ids, fn(x) { x != item })
          let body = json.array(next, json.string) |> json.to_string |> bit_array.from_string
          case storage.put_if_match(path, obj.etag, body) {
            Ok(_) -> Ok(Nil)
            Error(port.PreconditionFailed) if attempts > 1 ->
              update_string_set_remove(storage, path, item, attempts - 1)
            Error(err) -> Error(map_put_error(err))
          }
        }
      }
    }
    Error(err) -> Error(map_put_error(err))
  }
}

/// Creates a Profile 4 vault strictly from decoded deterministic `manifest_cbor`.
/// Enforces org membership when `enforce_org_membership == True` and
/// handles idempotent retries even after later manifest revisions.
pub fn create_vault(
  storage: Storage,
  creator_sub: String,
  vault_id: String,
  generation: String,
  manifest_cbor: BitArray,
  creator_signature: BitArray,
  enforce_org_membership: Bool,
) -> Result(#(VaultHead, String), StoreError) {
  use decoded <- result.try(decode_manifest_cbor(manifest_cbor))
  let mhash = v4_afk_auth.sha256_hex(manifest_cbor)
  use org_ok <- result.try(case decoded.org_id, enforce_org_membership {
    Some(org), True -> is_org_member(storage, org, creator_sub)
    _, _ -> Ok(True)
  })
  case org_ok {
    False -> Error(Forbidden)
    True -> {
      use creator <- result.try(
        list.find(decoded.members, fn(m) { m.sub == creator_sub && m.role == "owner" })
        |> result.replace_error(InvalidInput("creator_must_be_owner")),
      )
      case
        v4_afk_auth.valid_hex(vault_id, 32)
        && v4_afk_auth.valid_hex(generation, 32)
        && vault_id == decoded.genesis_vault_id
        && decoded.manifest_rev == 1
        && decoded.key_epoch == 1
        && decoded.creator_sub == creator_sub
        && v4_afk_auth.mldsa87_verify_domain(
          creator.user_sign_pk,
          <<manifest_sign_ctx:utf8>>,
          manifest_cbor,
          creator_signature,
        )
      {
        False -> Error(InvalidInput("invalid_initial_vault"))
        True -> {
          let entry = ManifestEntry(
            manifest_cbor:, author_sub: creator_sub, author_signature: creator_signature,
            succession: False, rotation_proof: None,
          )
          let entry_bytes = encode_manifest_entry(entry)
          let entry_hash = v4_afk_auth.sha256_hex(entry_bytes)
          use _ <- result.try(put_immutable_cas(storage, vault_manifest_entry_path(vault_id, entry_hash), entry_bytes, max_index_cas_retries))
          let head =
            VaultHead(
              vault_id:, vault_nonce: decoded.vault_nonce, creator_sub: decoded.creator_sub,
              seq: 0, epoch: 1, manifest_rev: 1, manifest_hash: mhash,
              generation:, org_id: decoded.org_id, rekey_pending: False,
              members: decoded.members, removed_members: [], pending_removals: [],
              pinned_keys: pins_from_members(decoded.members),
              member_key_versions: key_versions_from_members(decoded.members),
              manifest_refs: dict.from_list([#(1, entry_hash)]),
              log_refs: dict.new(),
              versions: dict.new(),
            )
          use head_bytes <- result.try(encode_head_checked(head))
          case storage.put_if_none_match(vault_head_path(vault_id), head_bytes) {
            Ok(etag) -> {
              use _ <- result.try(case head.org_id {
                Some(org_id) -> update_string_set_add(storage, org_vaults_path(org_id), vault_id, max_index_cas_retries)
                None -> Ok(Nil)
              })
              Ok(#(head, etag))
            }
            Error(port.PreconditionFailed) ->
              case read_head(storage, vault_id) {
                Ok(#(existing, etag)) -> {
                  let matches_genesis = case existing.generation == generation {
                    False -> False
                    True ->
                      case existing.manifest_rev == 1 && existing.manifest_hash == mhash {
                        True -> True
                        False ->
                          case read_manifest_at(storage, existing, 1) {
                            Ok(rev1) -> v4_afk_auth.sha256_hex(rev1.manifest_cbor) == mhash
                            Error(_) -> False
                          }
                      }
                  }
                  case matches_genesis {
                    True -> {
                      use _ <- result.try(case existing.org_id {
                        Some(org_id) -> update_string_set_add(storage, org_vaults_path(org_id), vault_id, max_index_cas_retries)
                        None -> Ok(Nil)
                      })
                      Ok(#(existing, etag))
                    }
                    False -> Error(VersionConflict("vault_exists"))
                  }
                }
                Error(err) -> Error(err)
              }
            Error(err) -> Error(map_put_error(err))
          }
        }
      }
    }
  }
}

pub fn list_org_vaults(storage: Storage, org_id: String) -> Result(List(String), StoreError) {
  case storage.read_object(org_vaults_path(org_id)) {
    Error(port.NotFound) -> Ok([])
    Error(err) -> Error(map_put_error(err))
    Ok(obj) -> decode_string_set(obj.bytes)
  }
}

pub fn find_active_member(head: VaultHead, sub: String) -> Result(Member, StoreError) {
  case list.contains(head.removed_members, sub) {
    True -> Error(Forbidden)
    False -> list.find(head.members, fn(m) { m.sub == sub }) |> result.replace_error(Forbidden)
  }
}

/// Atomic commit using content-addressed immutable log entry + `head` CAS as sole commit point.
pub fn commit_vault(
  storage: Storage,
  vault_id: String,
  actor_sub: String,
  req: CommitRequest,
) -> Result(#(VaultHead, String), StoreError) {
  use #(head, etag) <- result.try(read_head(storage, vault_id))
  case req.author_sub == actor_sub {
    False -> Error(Forbidden)
    True -> {
      use author <- result.try(find_active_member(head, actor_sub))
      case head.rekey_pending {
        True -> Error(RekeyRequired)
        False ->
          case req.epoch == head.epoch {
            False -> Error(EpochStale)
            True ->
              case req.manifest_rev == head.manifest_rev && req.manifest_hash == head.manifest_hash {
                False -> Error(ManifestConflict)
                True ->
                  case req.seq == head.seq + 1 && !list.is_empty(req.records) {
                    False -> Error(VersionConflict("seq_conflict"))
                    True -> {
                      let sign_body = encode_commit_cbor(vault_id, req)
                      case
                        v4_afk_auth.mldsa87_verify_domain(
                          author.user_sign_pk,
                          <<commit_sign_ctx:utf8>>,
                          sign_body,
                          req.author_signature,
                        )
                      {
                        False -> Error(InvalidSignature)
                        True -> {
                          use next_versions <- result.try(apply_record_versions(
                            vault_id, head.epoch, head.versions, req.records, dict.new(),
                          ))
                          let log_bytes = encode_commit_log(vault_id, req)
                          let commit_hash = v4_afk_auth.sha256_hex(log_bytes)
                          use _ <- result.try(put_immutable_cas(storage, vault_log_entry_path(vault_id, commit_hash), log_bytes, max_index_cas_retries))
                          let next_head =
                            VaultHead(
                              ..head,
                              seq: req.seq,
                              log_refs: trim_int_map(dict.insert(head.log_refs, req.seq, commit_hash), max_head_log_refs, False),
                              versions: next_versions,
                            )
                          use head_bytes <- result.try(encode_head_checked(next_head))
                          use new_etag <- result.map(
                            storage.put_if_match(vault_head_path(vault_id), etag, head_bytes)
                            |> result.map_error(map_put_error),
                          )
                          #(next_head, new_etag)
                        }
                      }
                    }
                  }
              }
          }
      }
    }
  }
}

fn apply_record_versions(
  vault_id: String,
  epoch: Int,
  versions: Dict(String, Int),
  records: List(CommitRecord),
  seen: Dict(String, Nil),
) -> Result(Dict(String, Int), StoreError) {
  case records {
    [] -> Ok(versions)
    [rec, ..rest] -> {
      let key = version_key(rec.item_id, rec.field_key)
      case rec.vault_id == vault_id && v4_afk_auth.valid_ident(rec.item_id) && v4_afk_auth.valid_ident(rec.field_key) {
        False -> Error(InvalidInput("invalid_record_id"))
        True ->
          case rec.epoch == epoch {
            False -> Error(EpochStale)
            True ->
              case dict.has_key(seen, key) {
                True -> Error(InvalidInput("duplicate_record_in_commit"))
                False -> {
                  let current = dict.get(versions, key) |> result.unwrap(0)
                  case rec.base_ver == current && rec.ver == current + 1 {
                    False -> Error(VersionConflict("base_ver_conflict"))
                    True ->
                      apply_record_versions(
                        vault_id, epoch, dict.insert(versions, key, rec.ver), rest, dict.insert(seen, key, Nil),
                      )
                  }
                }
              }
          }
      }
    }
  }
}

fn same_member_keys(a: Member, b: Member) -> Bool {
  a.user_enc_pk_hash == b.user_enc_pk_hash
  && a.user_sign_pk_hash == b.user_sign_pk_hash
  && a.recovery_sign_pk_hash == b.recovery_sign_pk_hash
}

fn check_pin(head: VaultHead, member: Member) -> Result(Nil, StoreError) {
  case dict.get(head.pinned_keys, member.sub) {
    Ok(pin)
      if pin.enc_pk_hash != member.user_enc_pk_hash
      || pin.sign_pk_hash != member.user_sign_pk_hash
      || pin.recovery_sign_pk_hash != member.recovery_sign_pk_hash
    -> Error(PinnedKeyMismatch(member.sub))
    _ -> Ok(Nil)
  }
}

fn check_members_pinned_unchanged(head: VaultHead, members: List(Member)) -> Result(Nil, StoreError) {
  list.try_each(members, fn(m) { check_pin(head, m) })
}

fn manifest_cbor_of(update: ManifestUpdate) -> #(String, BitArray) {
  case update {
    AutoJoin(h, c) -> #(h, c)
    RoleChange(_, _, h, c) -> #(h, c)
    RemoveMemberAndRekey(_, _, _, h, c) -> #(h, c)
    RotateMemberKeys(_, _, _, _, _, _, _, h, c) -> #(h, c)
  }
}

fn verify_same_existing_members_except(
  prev: List(Member),
  next: List(Member),
  exempt_sub: String,
  allow_role_change: Bool,
) -> Result(Nil, StoreError) {
  list.try_each(prev, fn(pm) {
    case pm.sub == exempt_sub {
      True -> Ok(Nil)
      False ->
        case list.find(next, fn(nm) { nm.sub == pm.sub }) {
          Error(_) -> Error(InvalidInput("manifest_member_mismatch"))
          Ok(nm) ->
            case same_member_keys(pm, nm) && { allow_role_change || pm.role == nm.role } {
              True -> Ok(Nil)
              False -> Error(InvalidInput("manifest_member_mismatch"))
            }
        }
    }
  })
}

fn encode_manifest_log_marker(
  vault_id: String,
  seq: Int,
  epoch: Int,
  manifest_rev: Int,
  manifest_hash: String,
  author_sub: String,
  succession: Bool,
) -> BitArray {
  json.object([
    #("kind", json.string("manifest")),
    #("vault_id", json.string(vault_id)),
    #("seq", json.int(seq)),
    #("epoch", json.int(epoch)),
    #("manifest_rev", json.int(manifest_rev)),
    #("manifest_hash", json.string(manifest_hash)),
    #("author_sub", json.string(author_sub)),
    #("succession", json.bool(succession)),
  ])
  |> json.to_string
  |> bit_array.from_string
}

/// Applies signed manifest changes strictly decoded from `manifest_cbor`.
/// Returns `#(committed_head, new_etag, succession, removed_subs)` so HTTP can
/// expose `x-manifest-succession` and immediately disconnect removed members' WS.
pub fn update_manifest(
  storage: Storage,
  vault_id: String,
  actor_sub: String,
  expected_manifest_rev: Int,
  author_signature: BitArray,
  update: ManifestUpdate,
) -> Result(#(VaultHead, String, Bool, List(String)), StoreError) {
  use #(head, etag) <- result.try(read_head(storage, vault_id))
  use actor <- result.try(find_active_member(head, actor_sub))
  use _ <- result.try(case expected_manifest_rev == head.manifest_rev {
    True -> Ok(Nil)
    False -> Error(ManifestConflict)
  })
  let #(mhash, mcbor) = manifest_cbor_of(update)
  use _ <- result.try(case v4_afk_auth.sha256_hex(mcbor) == mhash {
    True -> Ok(Nil)
    False -> Error(InvalidInput("manifest_hash_mismatch"))
  })
  use decoded <- result.try(decode_manifest_cbor(mcbor))
  let next_rev = head.manifest_rev + 1
  let next_seq = head.seq + 1
  // P2-F: immutable genesis fields must never change across manifest revisions.
  let nonce_ok = head.vault_nonce == "" || decoded.vault_nonce == head.vault_nonce
  let creator_ok = head.creator_sub == "" || decoded.creator_sub == head.creator_sub
  case
    decoded.manifest_rev == next_rev
    && decoded.org_id == head.org_id
    && nonce_ok
    && creator_ok
    && v4_afk_auth.mldsa87_verify_domain(
      actor.user_sign_pk,
      <<manifest_sign_ctx:utf8>>,
      mcbor,
      author_signature,
    )
  {
    False -> Error(InvalidSignature)
    True -> {
      use #(next_head, succession, rot_proof, removed_subs) <- result.try(
        build_next_manifest_head(head, actor, decoded, mhash, next_seq, next_rev, update),
      )
      let entry = ManifestEntry(
        manifest_cbor: mcbor, author_sub: actor_sub, author_signature:,
        succession:, rotation_proof: rot_proof,
      )
      let entry_bytes = encode_manifest_entry(entry)
      let entry_hash = v4_afk_auth.sha256_hex(entry_bytes)
      use _ <- result.try(put_immutable_cas(storage, vault_manifest_entry_path(vault_id, entry_hash), entry_bytes, max_index_cas_retries))
      // Record a manifest-marker entry at `log_refs[next_seq]` so seq has zero gaps.
      let marker_bytes =
        encode_manifest_log_marker(vault_id, next_seq, next_head.epoch, next_rev, mhash, actor_sub, succession)
      let marker_hash = v4_afk_auth.sha256_hex(marker_bytes)
      use _ <- result.try(put_immutable_cas(storage, vault_log_entry_path(vault_id, marker_hash), marker_bytes, max_index_cas_retries))
      let committed =
        VaultHead(
          ..next_head,
          manifest_refs: trim_int_map(dict.insert(head.manifest_refs, next_rev, entry_hash), max_head_manifest_refs, True),
          log_refs: trim_int_map(dict.insert(head.log_refs, next_seq, marker_hash), max_head_log_refs, False),
        )
      use head_bytes <- result.try(encode_head_checked(committed))
      use new_etag <- result.map(
        storage.put_if_match(vault_head_path(vault_id), etag, head_bytes)
        |> result.map_error(map_put_error),
      )
      #(committed, new_etag, succession, removed_subs)
    }
  }
}

fn require_admin_role(actor: Member) -> Result(Nil, StoreError) {
  case actor.role == "owner" || actor.role == "admin" {
    True -> Ok(Nil)
    False -> Error(Forbidden)
  }
}

fn build_next_manifest_head(
  head: VaultHead,
  actor: Member,
  decoded: DecodedManifest,
  mhash: String,
  next_seq: Int,
  next_rev: Int,
  update: ManifestUpdate,
) -> Result(#(VaultHead, Bool, Option(RotationProofRecord), List(String)), StoreError) {
  case update {
    AutoJoin(_, _) -> {
      use _ <- result.try(require_admin_role(actor))
      use _ <- result.try(case head.org_id {
        Some(_) -> Ok(Nil)
        None -> Error(Forbidden)
      })
      case decoded.key_epoch == head.epoch && list.length(decoded.members) == list.length(head.members) + 1 {
        False -> Error(InvalidInput("invalid_auto_join"))
        True -> {
          use _ <- result.try(verify_same_existing_members_except(head.members, decoded.members, "", False))
          let added = list.filter(decoded.members, fn(m) { !member_has_sub(head.members, m.sub) })
          case added {
            [new_member] -> {
              use _ <- result.try(case new_member.role == "owner" && actor.role != "owner" {
                True -> Error(Forbidden)
                False -> Ok(Nil)
              })
              use _ <- result.try(check_pin(head, new_member))
              let pinned_keys =
                dict.insert(
                  head.pinned_keys,
                  new_member.sub,
                  MemberPin(new_member.user_enc_pk_hash, new_member.user_sign_pk_hash, new_member.recovery_sign_pk_hash),
                )
              let next_pending = list.filter(head.pending_removals, fn(s) { s != new_member.sub })
              let next_head = VaultHead(
                ..head,
                seq: next_seq,
                manifest_rev: next_rev,
                manifest_hash: mhash,
                rekey_pending: !list.is_empty(next_pending),
                members: decoded.members,
                removed_members: list.filter(head.removed_members, fn(s) { s != new_member.sub }),
                pending_removals: next_pending,
                pinned_keys:,
              )
              Ok(#(next_head, False, None, []))
            }
            _ -> Error(InvalidInput("invalid_auto_join"))
          }
        }
      }
    }
    RoleChange(target_sub, new_role, _, _) -> {
      use _ <- result.try(require_admin_role(actor))
      use _ <- result.try(case decoded.key_epoch == head.epoch && valid_role(new_role) {
        True -> Ok(Nil)
        False -> Error(InvalidInput("invalid_role_change"))
      })
      use target <- result.try(
        list.find(head.members, fn(m) { m.sub == target_sub }) |> result.replace_error(NotFound),
      )
      use _ <- result.try(case { target.role == "owner" || new_role == "owner" } && actor.role != "owner" {
        True -> Error(Forbidden)
        False -> Ok(Nil)
      })
      let owner_count = list.count(head.members, fn(m) { m.role == "owner" })
      use _ <- result.try(case target.role == "owner" && new_role != "owner" && owner_count <= 1 {
        True -> Error(Forbidden)
        False -> Ok(Nil)
      })
      use _ <- result.try(verify_same_existing_members_except(head.members, decoded.members, target_sub, False))
      use _ <- result.try(case list.length(decoded.members) == list.length(head.members) {
        True -> Ok(Nil)
        False -> Error(InvalidInput("manifest_member_mismatch"))
      })
      case list.find(decoded.members, fn(m) { m.sub == target_sub }) {
        Ok(updated) ->
          case updated.role == new_role && same_member_keys(target, updated) {
            True -> {
              let next_head =
                VaultHead(..head, seq: next_seq, manifest_rev: next_rev, manifest_hash: mhash, members: decoded.members)
              Ok(#(next_head, False, None, []))
            }
            False -> Error(InvalidInput("manifest_member_mismatch"))
          }
        Error(_) -> Error(InvalidInput("manifest_member_mismatch"))
      }
    }
    RemoveMemberAndRekey(target_subs, promote_owner_sub, next_epoch, _, _) -> {
      use _ <- result.try(case decoded.key_epoch == next_epoch && next_epoch == head.epoch + 1 {
        True -> Ok(Nil)
        False -> Error(InvalidInput("invalid_rekey"))
      })
      use _ <- result.try(case !list.is_empty(target_subs) && unique_strings(target_subs, dict.new()) {
        True -> Ok(Nil)
        False -> Error(InvalidInput("invalid_targets"))
      })
      use _ <- result.try(case list.contains(target_subs, actor.sub) {
        True -> Error(Forbidden)
        False -> Ok(Nil)
      })
      use _ <- result.try(
        list.try_each(target_subs, fn(sub) {
          let in_active = member_has_sub(head.members, sub)
          let in_pending = list.contains(head.pending_removals, sub)
          case in_active || in_pending {
            True -> Ok(Nil)
            False -> Error(NotFound)
          }
        }),
      )
      let owner_removed =
        list.any(head.members, fn(m) { m.role == "owner" && list.contains(target_subs, m.sub) })
      let survivors_prev = list.filter(head.members, fn(m) { !list.contains(target_subs, m.sub) })
      let remaining_owners = list.count(survivors_prev, fn(m) { m.role == "owner" })
      let remaining_admins = list.count(survivors_prev, fn(m) { m.role == "admin" })
      // BUG-M2: promote_owner_sub is permitted ONLY during genuine zero-owner succession.
      use _ <- result.try(case promote_owner_sub, remaining_owners > 0 {
        Some(_), True -> Error(Forbidden)
        _, _ -> Ok(Nil)
      })
      use succession <- result.try(case actor.role {
        "owner" -> Ok(False)
        "admin" ->
          case remaining_owners == 0 {
            True ->
              case promote_owner_sub {
                Some(_) -> Ok(True)
                None -> Error(Forbidden)
              }
            False ->
              case owner_removed {
                True -> Error(Forbidden)
                False -> Ok(False)
              }
          }
        _ ->
          // Plain member emergency succession: ONLY when NO owner AND NO admin remain.
          case remaining_owners == 0 && remaining_admins == 0, promote_owner_sub {
            True, Some(_) -> Ok(True)
            _, _ -> Error(Forbidden)
          }
      })
      use _ <- result.try(case promote_owner_sub {
        None -> Ok(Nil)
        Some(p) ->
          case member_has_sub(survivors_prev, p) {
            True -> Ok(Nil)
            False -> Error(InvalidInput("invalid_promote_target"))
          }
      })
      use _ <- result.try(
        case list.length(decoded.members) == list.length(survivors_prev)
          && !list.any(decoded.members, fn(m) { list.contains(target_subs, m.sub) })
        {
          True -> Ok(Nil)
          False -> Error(InvalidInput("manifest_member_mismatch"))
        },
      )
      use _ <- result.try(check_members_pinned_unchanged(head, decoded.members))
      // Verify every survivor keeps identical keys and exact role (except promoted owner).
      use _ <- result.try(
        list.try_each(survivors_prev, fn(pm) {
          case list.find(decoded.members, fn(nm) { nm.sub == pm.sub }) {
            Error(_) -> Error(InvalidInput("manifest_member_mismatch"))
            Ok(nm) -> {
              let expected_role = case promote_owner_sub {
                Some(p) if p == pm.sub -> "owner"
                _ -> pm.role
              }
              case same_member_keys(pm, nm) && nm.role == expected_role {
                True -> Ok(Nil)
                False -> Error(InvalidInput("manifest_member_mismatch"))
              }
            }
          }
        }),
      )
      let next_pending = list.filter(head.pending_removals, fn(s) { !list.contains(target_subs, s) })
      let next_removed =
        list.fold(target_subs, head.removed_members, fn(acc, sub) {
          case list.contains(acc, sub) {
            True -> acc
            False -> [sub, ..acc]
          }
        })
      let next_head = VaultHead(
        ..head,
        seq: next_seq,
        epoch: next_epoch,
        manifest_rev: next_rev,
        manifest_hash: mhash,
        rekey_pending: !list.is_empty(next_pending),
        members: decoded.members,
        removed_members: next_removed,
        pending_removals: next_pending,
      )
      Ok(#(next_head, succession, None, target_subs))
    }
    RotateMemberKeys(
      target_sub, new_kv, new_rec_pub, new_rec_pk_opt, prev_rec_pk, endorsement, next_epoch, _, _,
    ) -> {
      // Plain member may rotate their own keys; admins/owners may submit for others too (P1-D).
      use _ <- result.try(case actor.role == "member" && actor.sub != target_sub {
        True -> Error(Forbidden)
        False -> Ok(Nil)
      })
      use _ <- result.try(case decoded.key_epoch == next_epoch && next_epoch == head.epoch + 1 {
        True -> Ok(Nil)
        False -> Error(InvalidInput("invalid_rekey"))
      })
      use _ <- result.try(case valid_recovery_pub(new_rec_pub) {
        True -> Ok(Nil)
        False -> Error(InvalidInput("invalid_recovery_pub"))
      })
      let prev_kv = dict.get(head.member_key_versions, target_sub) |> result.unwrap(1)
      use _ <- result.try(case new_kv > prev_kv {
        True -> Ok(Nil)
        False -> Error(VersionConflict("key_version_conflict"))
      })
      use target <- result.try(
        list.find(head.members, fn(m) { m.sub == target_sub }) |> result.replace_error(NotFound),
      )
      use _ <- result.try(case v4_afk_auth.sha256_hex(prev_rec_pk) == target.recovery_sign_pk_hash {
        True -> Ok(Nil)
        False -> Error(PinnedKeyMismatch(target_sub))
      })
      let next_rec_pk = case new_rec_pk_opt {
        Some(pk) -> pk
        None -> prev_rec_pk
      }
      use _ <- result.try(case bit_array.byte_size(next_rec_pk) == mldsa87_pk_bytes {
        True -> Ok(Nil)
        False -> Error(InvalidInput("invalid_recovery_sign_pk"))
      })
      use _ <- result.try(case list.length(decoded.members) == list.length(head.members) {
        True -> Ok(Nil)
        False -> Error(InvalidInput("manifest_member_mismatch"))
      })
      use _ <- result.try(verify_same_existing_members_except(head.members, decoded.members, target_sub, False))
      use updated_full <- result.try(
        list.find(decoded.full_members, fn(m) { m.sub == target_sub })
        |> result.replace_error(InvalidInput("manifest_member_mismatch")),
      )
      case
        updated_full.role == target.role
        && v4_afk_auth.sha256_hex(next_rec_pk) == updated_full.recovery_sign_pk_hash
        && verify_recovery_endorsement(
          target_sub, new_kv, updated_full.user_sign_pk, updated_full.user_enc_pk,
          new_rec_pub, next_rec_pk, endorsement, prev_rec_pk,
        )
      {
        False -> Error(InvalidSignature)
        True -> {
          let pinned_keys =
            dict.insert(
              head.pinned_keys,
              target_sub,
              MemberPin(
                updated_full.user_enc_pk_hash,
                updated_full.user_sign_pk_hash,
                updated_full.recovery_sign_pk_hash,
              ),
            )
          let proof = RotationProofRecord(
            target_sub:, key_version: new_kv, new_recovery_pub: new_rec_pub,
            new_recovery_sign_pk: next_rec_pk, prev_recovery_sign_pk: prev_rec_pk,
            recovery_endorsement: endorsement,
          )
          let next_head = VaultHead(
            ..head,
            seq: next_seq,
            epoch: next_epoch,
            manifest_rev: next_rev,
            manifest_hash: mhash,
            members: decoded.members,
            pinned_keys:,
            member_key_versions: dict.insert(head.member_key_versions, target_sub, new_kv),
          )
          Ok(#(next_head, False, Some(proof), []))
        }
      }
    }
  }
}

/// Invoked by AFK ID event consumer on `member.removed`:
/// - Returns `Ok(False)` WITHOUT freezing the vault if `sub` is NOT in `head.members`.
/// - Otherwise removes `sub` from active members, retains its historical key pin,
///   adds `sub` to `pending_removals`, sets `rekey_pending: true`, and returns `Ok(True)`.
pub fn mark_member_removed_for_rekey(
  storage: Storage,
  vault_id: String,
  sub: String,
) -> Result(Bool, StoreError) {
  mark_removed_cas(storage, vault_id, sub, max_index_cas_retries)
}

fn mark_removed_cas(storage: Storage, vault_id: String, sub: String, attempts: Int) -> Result(Bool, StoreError) {
  case read_head(storage, vault_id) {
    Error(NotFound) -> Ok(False)
    Error(err) -> Error(err)
    Ok(#(head, etag)) ->
      case list.find(head.members, fn(m) { m.sub == sub }) {
        Error(_) -> Ok(False)
        Ok(m) -> {
          let pinned_keys =
            dict.insert(
              head.pinned_keys,
              m.sub,
              MemberPin(m.user_enc_pk_hash, m.user_sign_pk_hash, m.recovery_sign_pk_hash),
            )
          let next_members = list.filter(head.members, fn(x) { x.sub != sub })
          let next_removed = case list.contains(head.removed_members, sub) {
            True -> head.removed_members
            False -> [sub, ..head.removed_members]
          }
          let next_pending = case list.contains(head.pending_removals, sub) {
            True -> head.pending_removals
            False -> [sub, ..head.pending_removals]
          }
          let next_head =
            VaultHead(
              ..head,
              rekey_pending: True,
              members: next_members,
              removed_members: next_removed,
              pending_removals: next_pending,
              pinned_keys:,
            )
          use head_bytes <- result.try(encode_head_checked(next_head))
          case storage.put_if_match(vault_head_path(vault_id), etag, head_bytes) {
            Ok(_) -> Ok(True)
            Error(port.PreconditionFailed) if attempts > 1 ->
              mark_removed_cas(storage, vault_id, sub, attempts - 1)
            Error(err) -> Error(map_put_error(err))
          }
        }
      }
  }
}

pub fn encode_commit_log(vault_id: String, req: CommitRequest) -> BitArray {
  json.object([
    #("vault_id", json.string(vault_id)),
    #("seq", json.int(req.seq)),
    #("epoch", json.int(req.epoch)),
    #("manifest_rev", json.int(req.manifest_rev)),
    #("manifest_hash", json.string(req.manifest_hash)),
    #("author_sub", json.string(req.author_sub)),
    #("author_signature", json.string(v4_afk_auth.b64url_encode(req.author_signature))),
    #(
      "records",
      json.array(req.records, fn(r) {
        json.object([
          #("vault_id", json.string(r.vault_id)),
          #("epoch", json.int(r.epoch)),
          #("item_id", json.string(r.item_id)),
          #("field_key", json.string(r.field_key)),
          #("ver", json.int(r.ver)),
          #("base_ver", json.int(r.base_ver)),
          #("nonce", json.string(v4_afk_auth.b64url_encode(r.nonce))),
          #("ciphertext", json.string(v4_afk_auth.b64url_encode(r.ciphertext))),
        ])
      }),
    ),
  ])
  |> json.to_string
  |> bit_array.from_string
}

/// Exact deterministic CBOR encoding matching `packages/profile4/src/vault_p4.pion` `commit_body_bytes`.
pub fn encode_commit_cbor(vault_id: String, req: CommitRequest) -> BitArray {
  let records_cbor =
    list.fold(req.records, cbor_head(4, list.length(req.records)), fn(acc, r) {
      let item =
        bit_array.concat([
          cbor_head(4, 8),
          cbor_text(r.vault_id),
          cbor_head(0, r.epoch),
          cbor_text(r.item_id),
          cbor_text(r.field_key),
          cbor_head(0, r.ver),
          cbor_head(0, r.base_ver),
          cbor_bytes(r.nonce),
          cbor_bytes(r.ciphertext),
        ])
      bit_array.append(acc, item)
    })
  bit_array.concat([
    cbor_head(4, 8),
    cbor_head(0, 4),
    cbor_text(vault_id),
    cbor_head(0, req.seq),
    cbor_head(0, req.epoch),
    cbor_head(0, req.manifest_rev),
    cbor_text(req.manifest_hash),
    cbor_text(req.author_sub),
    records_cbor,
  ])
}
