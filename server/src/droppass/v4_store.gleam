//// Pure S3/R2 CAS storage layer for DropPass Profile 4 (zero PostgreSQL).
//// - Hard CBOR nesting depth cap (`max_cbor_depth = 8`) and global cumulative
////   item budget (`max_cbor_items = 65_536`) defending against flat and nested DoS payloads.
//// - O(1) bounded `VaultHead`: immutable 256-entry content-addressed `log-pages` and
////   `manifest-pages` plus 64 immutable `ver-shards` (SHA-256 pinned in `head` CAS).
//// - Full deterministic CBOR decoding for AccountKeyset (binding `user_enc_pk` in
////   recovery endorsements, 4/5/6-field RecoveryEnvelope, transfer authorization,
////   strict `recovery_pub` validation, endorsed jump catch-up)
////   and VaultManifest (immutable `vault_nonce`/`creator_sub`/`org_id`, epoch-key coverage).
//// - Batch `RemoveMemberAndRekey` counting active owners/admins BEFORE removing targets
////   (excluding `pending_removals`), BUG-M2 `promote_owner_sub` guard, empty-vault
////   returning-member re-entry, endorsed member self-rotation preserving key history,
////   and active org membership checks on `AutoJoin`.

import crypto_kit
import droppass/v4_afk_auth
import gleam/bit_array
import gleam/dict.{type Dict}
import gleam/dynamic/decode.{type Decoder}
import gleam/int
import gleam/json.{type Json}
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/order
import gleam/result
import gleam/string
import open_loop/storage/port.{type Storage}

const max_index_cas_retries = 8

const max_cbor_depth = 8

const max_cbor_items = 65_536

const max_head_bytes = 524_288

pub const ref_page_size = 256

pub const ver_shard_count = 64

pub const ver_page_max_rows = 1024

const max_ver_trie_depth = 64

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
    device_public_keys: Dict(String, String),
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
    device_hashes: Dict(String, String),
    device_count: Int,
    updated_by_device: String,
  )
}

pub type MemberPin {
  MemberPin(
    enc_pk_hash: String,
    sign_pk_hash: String,
    recovery_sign_pk_hash: String,
    key_version: Int,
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
    key_version: Int,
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

pub type OrgMemberState {
  OrgMemberState(
    status: String,
    last_event_seq: Int,
    pending_vaults: List(String),
  )
}

pub type VaultDirectory {
  VaultDirectory(
    vault_id: String,
    manifest_rev: Int,
    epoch: Int,
    succession: Bool,
    members: List(DirectoryMember),
    pending_removals: List(String),
    rotation_proof: Option(RotationProofRecord),
  )
}

pub type PendingEnrollment {
  PendingEnrollment(
    sub: String,
    role: String,
    key_version: Int,
    user_enc_pk: BitArray,
    user_sign_pk: BitArray,
    recovery_sign_pk: BitArray,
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
    min_retained_epoch: Int,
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
    member_event_seqs: Dict(String, Int),
    manifest_page_hashes: Dict(Int, String),
    log_page_hashes: Dict(Int, String),
    ver_shard_hashes: Dict(Int, String),
    epoch_live_counts: Dict(Int, Int),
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
  AutoJoin(
    next_manifest_hash: String,
    manifest_cbor: BitArray,
    rotation_proof: Option(RotationProofRecord),
  )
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
  RollbackDetected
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

pub fn keyset_version_path(sub: String, key_version: Int) -> String {
  "v4/accounts/"
  <> v4_afk_auth.sub_key_hash(sub)
  <> "/keysets/"
  <> int.to_string(key_version)
}

pub fn vault_head_path(vault_id: String) -> String {
  "v4/vaults/" <> vault_id <> "/head"
}

pub fn vault_manifest_entry_path(
  vault_id: String,
  entry_hash: String,
) -> String {
  "v4/vaults/" <> vault_id <> "/manifests/" <> entry_hash
}

pub fn vault_staged_manifest_path(
  vault_id: String,
  manifest_hash: String,
) -> String {
  "v4/vaults/" <> vault_id <> "/staged_manifests/" <> manifest_hash
}

pub fn vault_log_entry_path(vault_id: String, commit_hash: String) -> String {
  "v4/vaults/" <> vault_id <> "/log/" <> commit_hash
}

pub fn ref_page_index(seq_or_rev: Int) -> Int {
  { seq_or_rev - 1 } / ref_page_size
}

pub fn vault_log_page_path(vault_id: String, page_hash: String) -> String {
  "v4/vaults/" <> vault_id <> "/log-pages/" <> page_hash <> ".cbor"
}

pub fn vault_manifest_page_path(vault_id: String, page_hash: String) -> String {
  "v4/vaults/" <> vault_id <> "/manifest-pages/" <> page_hash <> ".cbor"
}

pub fn version_shard_bucket(item_id: String, field_key: String) -> Int {
  case ver_key_hash(item_id, field_key) {
    <<first_byte:8, _:bytes>> -> first_byte % ver_shard_count
    _ -> 0
  }
}

pub fn vault_ver_shard_path(
  vault_id: String,
  bucket: Int,
  shard_hash: String,
) -> String {
  "v4/vaults/"
  <> vault_id
  <> "/ver-shards/"
  <> int.to_string(bucket)
  <> "/"
  <> shard_hash
  <> ".cbor"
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

pub fn org_member_path(org_id: String, sub: String) -> String {
  org_members_path(org_id) <> "/" <> v4_afk_auth.sub_key_hash(sub)
}

pub fn sub_orgs_path(sub: String) -> String {
  "v4/sub_orgs/" <> v4_afk_auth.sub_key_hash(sub)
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
fn put_immutable_cas(
  storage: Storage,
  path: String,
  body: BitArray,
  attempts: Int,
) -> Result(Nil, StoreError) {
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
  && m.key_version >= 1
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
          case
            b31 == 127
            && mid
            == <<
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
              255,
            >>
          {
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
          case crypto_kit.hex_decode(hex) {
            Ok(raw) -> is_canonical_x25519(raw)
            Error(_) -> False
          }
      }
    "x25519-mlkem768:" <> payload ->
      case string.length(pub_text) == 1638 {
        False -> False
        True ->
          case v4_afk_auth.b64url_decode(payload) {
            Ok(<<x_pub:bytes-size(32), _kem:bytes-size(1184)>>) ->
              is_canonical_x25519(x_pub)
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
    <<major:size(3), value:size(5), rest:bytes>> if value < 24 ->
      Ok(#(major, value, rest))
    <<major:size(3), 24:size(5), value:size(8), rest:bytes>> if value >= 24 ->
      Ok(#(major, value, rest))
    <<major:size(3), 25:size(5), value:size(16), rest:bytes>> if value > 255 ->
      Ok(#(major, value, rest))
    <<major:size(3), 26:size(5), value:size(32), rest:bytes>>
      if value > 65_535
    -> Ok(#(major, value, rest))
    <<major:size(3), 27:size(5), value:size(64), rest:bytes>>
      if value > 4_294_967_295
    -> Ok(#(major, value, rest))
    _ -> Error(Nil)
  }
}

fn read_cbor_val(
  input: BitArray,
  depth: Int,
  remaining_items: Int,
) -> Result(#(CborVal, BitArray, Int), Nil) {
  case depth > max_cbor_depth || remaining_items <= 0 {
    True -> Error(Nil)
    False -> {
      let next_budget = remaining_items - 1
      case input {
        <<7:size(3), 22:size(5), rest:bytes>> -> Ok(#(CNull, rest, next_budget))
        _ -> {
          use #(major, arg, rest) <- result.try(read_cbor_head(input))
          case major {
            0 -> Ok(#(CUint(arg), rest, next_budget))
            2 ->
              case rest {
                <<value:bytes-size(arg), tail:bytes>> ->
                  Ok(#(CBytes(value), tail, next_budget))
                _ -> Error(Nil)
              }
            3 ->
              case rest {
                <<value:bytes-size(arg), tail:bytes>> ->
                  case bit_array.to_string(value) {
                    Ok(text) -> Ok(#(CText(text), tail, next_budget))
                    Error(_) -> Error(Nil)
                  }
                _ -> Error(Nil)
              }
            4 ->
              case depth + 1 > max_cbor_depth || arg > next_budget {
                True -> Error(Nil)
                False -> read_cbor_array(rest, arg, depth + 1, next_budget, [])
              }
            _ -> Error(Nil)
          }
        }
      }
    }
  }
}

fn read_cbor_array(
  input: BitArray,
  count: Int,
  depth: Int,
  remaining_items: Int,
  acc: List(CborVal),
) -> Result(#(CborVal, BitArray, Int), Nil) {
  case count {
    0 -> Ok(#(CArray(list.reverse(acc)), input, remaining_items))
    n if n > 0 ->
      case n > remaining_items {
        True -> Error(Nil)
        False -> {
          use #(item, rest, next_budget) <- result.try(read_cbor_val(
            input,
            depth,
            remaining_items,
          ))
          read_cbor_array(rest, n - 1, depth, next_budget, [item, ..acc])
        }
      }
    _ -> Error(Nil)
  }
}

fn read_cbor_exact(input: BitArray) -> Result(CborVal, Nil) {
  use #(val, tail, _) <- result.try(read_cbor_val(input, 0, max_cbor_items))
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
    encode_recovery_endorsement_body(
      sub,
      key_version,
      user_sign_pk,
      user_enc_pk,
      recovery_pub,
      recovery_sign_pk,
    ),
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

pub fn decode_keyset_body(
  body_cbor: BitArray,
) -> Result(DecodedKeysetBody, StoreError) {
  use root <- result.try(
    read_cbor_exact(body_cbor)
    |> result.replace_error(InvalidInput("invalid_keyset_cbor")),
  )
  case root {
    CArray([
      CUint(4),
      CText(sub),
      CUint(key_version),
      CBytes(user_enc_pk),
      CBytes(user_sign_pk),
      CArray([
        CText(recovery_pub),
        CText(sealed_root),
        CBytes(recovery_sign_pk),
        CBytes(recovery_endorsement),
        ..tail
      ]),
      CArray(devices),
      CText(updated_by_device),
    ]) -> {
      use #(endorsed_key_version, transfer_authorization) <- result.try(
        recovery_trailer(tail, key_version),
      )
      use device_hashes <- result.try(validate_keyset_devices(
        devices,
        dict.new(),
      ))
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
            sub:,
            key_version:,
            user_enc_pk:,
            user_sign_pk:,
            recovery_pub:,
            sealed_root:,
            recovery_sign_pk:,
            recovery_endorsement:,
            endorsed_key_version:,
            transfer_authorization:,
            device_hashes:,
            device_count: list.length(devices),
            updated_by_device:,
          ))
        False -> Error(InvalidInput("invalid_keyset_cbor"))
      }
    }
    _ -> Error(InvalidInput("invalid_keyset_cbor"))
  }
}

fn validate_keyset_devices(
  devices: List(CborVal),
  seen: Dict(String, String),
) -> Result(Dict(String, String), StoreError) {
  case devices {
    [] -> Ok(seen)
    [CArray([CText(dev_id), CText(enc_hash), boxed]), ..rest] ->
      case
        v4_afk_auth.valid_ident(dev_id)
        && v4_afk_auth.valid_hex(enc_hash, 64)
        && valid_hybrid_box(boxed)
        && !dict.has_key(seen, dev_id)
      {
        True ->
          validate_keyset_devices(rest, dict.insert(seen, dev_id, enc_hash))
        False -> Error(InvalidInput("invalid_keyset_device"))
      }
    _ -> Error(InvalidInput("invalid_keyset_device"))
  }
}

pub fn encode_keyset(ks: KeysetRecord) -> BitArray {
  json.object([
    #(
      "device_public_keys",
      json.dict(ks.device_public_keys, fn(k) { k }, json.string),
    ),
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
    #(
      "device_public_keys",
      json.dict(ks.device_public_keys, fn(k) { k }, json.string),
    ),
    #("sub", json.string(ks.sub)),
    #("key_version", json.int(ks.key_version)),
    #("recovery_pub", json.string(ks.recovery_pub)),
    #("body_cbor", json.string(v4_afk_auth.b64url_encode(ks.body_cbor))),
    #("signature", json.string(v4_afk_auth.b64url_encode(ks.signature))),
  ])
}

pub fn decode_keyset(raw: BitArray) -> Result(KeysetRecord, StoreError) {
  use text <- result.try(
    bit_array.to_string(raw)
    |> result.replace_error(InvalidInput("invalid_keyset")),
  )
  let decoder = {
    use sub <- decode.field("sub", decode.string)
    use key_version <- decode.field("key_version", decode.int)
    use sign_pk_b64 <- decode.field("user_sign_pk", decode.string)
    use recovery_pub <- decode.field("recovery_pub", decode.string)
    use body_b64 <- decode.field("body_cbor", decode.string)
    use device_public_keys <- decode.optional_field(
      "device_public_keys",
      dict.new(),
      decode.dict(decode.string, decode.string),
    )
    use sig_b64 <- decode.field("signature", decode.string)
    decode.success(#(
      sub,
      key_version,
      sign_pk_b64,
      recovery_pub,
      body_b64,
      sig_b64,
      device_public_keys,
    ))
  }
  use
    #(
      sub,
      key_version,
      sign_pk_b64,
      recovery_pub,
      body_b64,
      sig_b64,
      device_public_keys,
    )
  <- result.try(
    json.parse(text, decoder)
    |> result.replace_error(InvalidInput("invalid_keyset")),
  )
  use user_sign_pk <- result.try(
    v4_afk_auth.b64url_decode(sign_pk_b64)
    |> result.replace_error(InvalidInput("invalid_sign_pk")),
  )
  use body_cbor <- result.try(
    v4_afk_auth.b64url_decode(body_b64)
    |> result.replace_error(InvalidInput("invalid_body_cbor")),
  )
  use signature <- result.try(
    v4_afk_auth.b64url_decode(sig_b64)
    |> result.replace_error(InvalidInput("invalid_signature")),
  )
  case
    v4_afk_auth.valid_ident(sub)
    && key_version >= 1
    && bit_array.byte_size(user_sign_pk) == mldsa87_pk_bytes
    && bit_array.byte_size(signature) == mldsa87_sig_bytes
    && valid_recovery_pub(recovery_pub)
    && bit_array.byte_size(body_cbor) > 0
  {
    True ->
      Ok(KeysetRecord(
        sub:,
        key_version:,
        user_sign_pk:,
        recovery_pub:,
        body_cbor:,
        signature:,
        device_public_keys:,
      ))
    False -> Error(InvalidInput("invalid_keyset"))
  }
}

pub fn verify_keyset_signature(
  ks: KeysetRecord,
) -> Result(DecodedKeysetBody, StoreError) {
  use body <- result.try(
    decode_keyset_body(ks.body_cbor) |> result.replace_error(InvalidSignature),
  )
  use _ <- result.try(
    list.try_fold(dict.to_list(ks.device_public_keys), Nil, fn(_, entry) {
      let #(id, encoded) = entry
      let bad = InvalidInput("invalid_device_public_key")
      use pk <- result.try(
        v4_afk_auth.b64url_decode(encoded) |> result.replace_error(bad),
      )
      case
        bit_array.byte_size(pk) == hybrid_client_share_bytes
        && v4_afk_auth.b64url_encode(pk) == encoded
        && dict.get(body.device_hashes, id) == Ok(v4_afk_auth.sha256_hex(pk))
      {
        True -> Ok(Nil)
        False -> Error(bad)
      }
    }),
  )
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
      body.sub,
      body.endorsed_key_version,
      body.user_sign_pk,
      body.user_enc_pk,
      body.recovery_pub,
      body.recovery_sign_pk,
      body.recovery_endorsement,
      body.recovery_sign_pk,
    )
  {
    True -> Ok(body)
    False -> Error(InvalidSignature)
  }
}

pub fn read_keyset(
  storage: Storage,
  sub: String,
) -> Result(#(KeysetRecord, String), StoreError) {
  use obj <- result.try(
    storage.read_object(keyset_path(sub)) |> result.map_error(map_put_error),
  )
  use ks <- result.map(decode_keyset(obj.bytes))
  #(ks, obj.etag)
}

pub fn read_keyset_version(
  storage: Storage,
  sub: String,
  key_version: Int,
) -> Result(KeysetRecord, StoreError) {
  case v4_afk_auth.valid_ident(sub) && key_version >= 1 {
    False -> Error(InvalidInput("invalid_key_version"))
    True -> {
      use obj <- result.try(
        storage.read_object(keyset_version_path(sub, key_version))
        |> result.map_error(map_put_error),
      )
      decode_keyset(obj.bytes)
    }
  }
}

pub fn read_keyset_chain(
  storage: Storage,
  sub: String,
  from_version: Int,
  to_version: Int,
) -> Result(List(KeysetRecord), StoreError) {
  case
    v4_afk_auth.valid_ident(sub)
    && from_version >= 1
    && to_version >= from_version
    && to_version - from_version <= 256
  {
    False -> Error(InvalidInput("invalid_keyset_chain_range"))
    True ->
      int_range_inclusive(from_version, to_version)
      |> list.try_map(fn(ver) { read_keyset_version(storage, sub, ver) })
  }
}

pub fn create_keyset(
  storage: Storage,
  ks: KeysetRecord,
) -> Result(String, StoreError) {
  case ks.key_version == 1 {
    False -> Error(InvalidInput("initial_key_version_must_be_1"))
    True -> {
      use _ <- result.try(verify_keyset_signature(ks))
      let encoded = encode_keyset(ks)
      case storage.put_if_none_match(keyset_path(ks.sub), encoded) {
        Ok(etag) -> {
          use _ <- result.map(put_immutable_cas(
            storage,
            keyset_version_path(ks.sub, ks.key_version),
            encoded,
            max_index_cas_retries,
          ))
          etag
        }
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
  let same_signer =
    v4_afk_auth.ct_equal(next.recovery_sign_pk, prev.recovery_sign_pk)
  case next.endorsed_key_version == next.key_version {
    False ->
      next.key_version == prev.key_version + 1
      && v4_afk_auth.ct_equal(next.user_sign_pk, prev.user_sign_pk)
      && v4_afk_auth.ct_equal(next.user_enc_pk, prev.user_enc_pk)
      && same_signer
      && next.recovery_pub == prev.recovery_pub
      && next.endorsed_key_version == prev.endorsed_key_version
      && next.sealed_root == prev.sealed_root
      && v4_afk_auth.ct_equal(
        next.recovery_endorsement,
        prev.recovery_endorsement,
      )
      && next.transfer_authorization == prev.transfer_authorization
    True ->
      case same_signer, next.transfer_authorization {
        True, _ -> True
        False, None -> False
        False, Some(proof) ->
          verify_recovery_endorsement(
            next.sub,
            next.key_version,
            next.user_sign_pk,
            next.user_enc_pk,
            next.recovery_pub,
            next.recovery_sign_pk,
            proof,
            prev.recovery_sign_pk,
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
            True -> {
              use _ <- result.try(put_immutable_cas(
                storage,
                keyset_version_path(current.sub, current.key_version),
                encode_keyset(current),
                max_index_cas_retries,
              ))
              let encoded = encode_keyset(ks)
              use new_etag <- result.try(
                storage.put_if_match(
                  keyset_path(ks.sub),
                  expected_etag,
                  encoded,
                )
                |> result.map_error(map_put_error),
              )
              use _ <- result.map(put_immutable_cas(
                storage,
                keyset_version_path(ks.sub, ks.key_version),
                encoded,
                max_index_cas_retries,
              ))
              new_etag
            }
          }
      }
  }
}

// --- VaultManifest strict deterministic CBOR decoding ---

pub fn decode_manifest_cbor(
  mcbor: BitArray,
) -> Result(DecodedManifest, StoreError) {
  use root <- result.try(
    read_cbor_exact(mcbor)
    |> result.replace_error(InvalidInput("invalid_manifest_cbor")),
  )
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
      use #(members, full_members) <- result.try(
        parse_manifest_members(raw_members, [], []),
      )
      use keys <- result.try(
        parse_manifest_keys(raw_keys, key_epoch, members, dict.new(), []),
      )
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
            encode_manifest_genesis_bytes(
              vault_nonce,
              org_id,
              manifest_rev,
              key_epoch,
              creator_sub,
              raw_members,
            )
          let genesis_vault_id =
            string.slice(v4_afk_auth.sha256_hex(genesis_bytes), 0, 32)
          Ok(DecodedManifest(
            vault_nonce:,
            org_id:,
            manifest_rev:,
            key_epoch:,
            creator_sub:,
            members:,
            full_members:,
            epoch_key_subs: keys,
            genesis_vault_id:,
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
        CUint(key_version),
      ]),
      ..rest
    ] -> {
      let ok =
        v4_afk_auth.valid_ident(sub)
        && valid_role(role)
        && key_version >= 1
        && bit_array.byte_size(enc_pk) == hybrid_client_share_bytes
        && bit_array.byte_size(sign_pk) == mldsa87_pk_bytes
        && v4_afk_auth.sha256_hex(enc_pk) == enc_hash
        && v4_afk_auth.sha256_hex(sign_pk) == sign_hash
        && v4_afk_auth.valid_hex(rec_hash, 64)
      case ok {
        False -> Error(InvalidInput("invalid_manifest_member"))
        True -> {
          let m =
            Member(
              sub:,
              role:,
              user_enc_pk_hash: enc_hash,
              user_sign_pk_hash: sign_hash,
              recovery_sign_pk_hash: rec_hash,
              user_sign_pk: sign_pk,
              key_version:,
            )
          let dm =
            DirectoryMember(
              sub:,
              role:,
              user_enc_pk: enc_pk,
              user_sign_pk: sign_pk,
              user_enc_pk_hash: enc_hash,
              user_sign_pk_hash: sign_hash,
              recovery_sign_pk_hash: rec_hash,
              key_version:,
            )
          parse_manifest_members(rest, [m, ..acc], [dm, ..full_acc])
        }
      }
    }
    _ -> Error(InvalidInput("invalid_manifest_member"))
  }
}

fn min_live_epoch_of(
  epoch_live_counts: Dict(Int, Int),
  fallback_epoch: Int,
) -> Int {
  dict.fold(epoch_live_counts, None, fn(acc, epoch, count) {
    case count > 0, acc {
      True, None -> Some(epoch)
      True, Some(lo) if epoch < lo -> Some(epoch)
      _, _ -> acc
    }
  })
  |> option.unwrap(int.max(1, fallback_epoch))
}

fn apply_epoch_count_deltas(
  counts: Dict(Int, Int),
  deltas: List(#(Int, Int)),
) -> Dict(Int, Int) {
  list.fold(deltas, counts, fn(acc, pair) {
    let next = { dict.get(acc, pair.0) |> result.unwrap(0) } + pair.1
    case next > 0 {
      True -> dict.insert(acc, pair.0, next)
      False -> dict.delete(acc, pair.0)
    }
  })
}

fn int_int_map_json(m: Dict(Int, Int)) -> Json {
  json.object(
    list.map(dict.to_list(m), fn(row) {
      #(int.to_string(row.0), json.int(row.1))
    }),
  )
}

fn decode_int_int_map(raw: Dict(String, Int)) -> Result(Dict(Int, Int), Nil) {
  dict.fold(raw, Ok(dict.new()), fn(acc_res, k, v) {
    use acc <- result.try(acc_res)
    case int.parse(k) {
      Ok(epoch) if epoch >= 1 && v >= 1 -> Ok(dict.insert(acc, epoch, v))
      _ -> Error(Nil)
    }
  })
}

fn min_retained_epoch_of(
  epoch_keys: List(#(String, Int)),
  key_epoch: Int,
) -> Int {
  case epoch_keys {
    [] -> int.max(1, key_epoch)
    _ -> {
      let lo =
        list.fold(epoch_keys, key_epoch, fn(acc, pair) {
          case pair.1 > 0 && pair.1 < acc {
            True -> pair.1
            False -> acc
          }
        })
      int.max(1, lo)
    }
  }
}

fn cbor_val_bytes(val: CborVal) -> Result(BitArray, StoreError) {
  case val {
    CArray([CBytes(resp_share), CBytes(nonce), CBytes(ct)]) ->
      Ok(
        bit_array.concat([
          cbor_head(4, 3),
          cbor_bytes(resp_share),
          cbor_bytes(nonce),
          cbor_bytes(ct),
        ]),
      )
    _ -> Error(InvalidInput("invalid_manifest_epoch_key"))
  }
}

fn decode_manifest_epoch_key_hashes(
  mcbor: BitArray,
) -> Result(Dict(#(String, Int), String), StoreError) {
  use root <- result.try(
    read_cbor_exact(mcbor)
    |> result.replace_error(InvalidInput("invalid_manifest_cbor")),
  )
  case root {
    CArray([_, _, _, _, _, _, _, _, CArray(raw_keys)]) ->
      list.try_fold(raw_keys, dict.new(), fn(acc, item) {
        case item {
          CArray([CText(sub), CUint(epoch), boxed]) -> {
            use boxed_cbor <- result.map(cbor_val_bytes(boxed))
            dict.insert(acc, #(sub, epoch), v4_afk_auth.sha256_hex(boxed_cbor))
          }
          _ -> Error(InvalidInput("invalid_manifest_epoch_key"))
        }
      })
    _ -> Error(InvalidInput("invalid_manifest_cbor"))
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
        True ->
          parse_manifest_keys(
            rest,
            max_epoch,
            members,
            dict.insert(seen, k, Nil),
            [#(sub, epoch), ..acc],
          )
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
    list.fold(
      raw_members,
      cbor_head(4, list.length(raw_members)),
      fn(acc, item) {
        case item {
          CArray([
            CText(sub),
            CText(role),
            CBytes(enc_pk),
            CBytes(sign_pk),
            CText(enc_hash),
            CText(sign_hash),
            CText(rec_hash),
            CUint(key_version),
          ]) ->
            bit_array.concat([
              acc,
              cbor_head(4, 8),
              cbor_text(sub),
              cbor_text(role),
              cbor_bytes(enc_pk),
              cbor_bytes(sign_pk),
              cbor_text(enc_hash),
              cbor_text(sign_hash),
              cbor_text(rec_hash),
              cbor_head(0, key_version),
            ])
          _ -> acc
        }
      },
    )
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
    #("key_version", json.int(m.key_version)),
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
    #(
      "new_recovery_sign_pk",
      json.string(v4_afk_auth.b64url_encode(proof.new_recovery_sign_pk)),
    ),
    #(
      "prev_recovery_sign_pk",
      json.string(v4_afk_auth.b64url_encode(proof.prev_recovery_sign_pk)),
    ),
    #(
      "recovery_endorsement",
      json.string(v4_afk_auth.b64url_encode(proof.recovery_endorsement)),
    ),
  ])
}

pub fn rotation_proof_decoder() -> Decoder(RotationProofRecord) {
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
    Ok(new_recovery_sign_pk),
      Ok(prev_recovery_sign_pk),
      Ok(recovery_endorsement)
    ->
      decode.success(RotationProofRecord(
        target_sub:,
        key_version:,
        new_recovery_pub:,
        new_recovery_sign_pk:,
        prev_recovery_sign_pk:,
        recovery_endorsement:,
      ))
    _, _, _ ->
      decode.failure(
        RotationProofRecord("", 0, "", <<>>, <<>>, <<>>),
        "invalid_rotation_proof",
      )
  }
}

pub fn directory_json(dir: VaultDirectory) -> Json {
  directory_json_with_pending(dir, [])
}

pub fn directory_json_with_pending(
  dir: VaultDirectory,
  pending_enrollments: List(PendingEnrollment),
) -> Json {
  let base = [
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
          #(
            "user_enc_pk",
            json.string(v4_afk_auth.b64url_encode(m.user_enc_pk)),
          ),
          #(
            "user_sign_pk",
            json.string(v4_afk_auth.b64url_encode(m.user_sign_pk)),
          ),
          #("user_enc_pk_hash", json.string(m.user_enc_pk_hash)),
          #("user_sign_pk_hash", json.string(m.user_sign_pk_hash)),
          #("recovery_sign_pk_hash", json.string(m.recovery_sign_pk_hash)),
        ])
      }),
    ),
    #("pending_removals", json.array(dir.pending_removals, json.string)),
    #("rotation_proof", case dir.rotation_proof {
      Some(p) -> rotation_proof_json(p)
      None -> json.null()
    }),
  ]
  let fields = case pending_enrollments {
    [] -> base
    items ->
      list.append(base, [
        #(
          "pending_enrollments",
          json.array(items, fn(p) {
            json.object([
              #("sub", json.string(p.sub)),
              #("role", json.string(p.role)),
              #("key_version", json.int(p.key_version)),
              #(
                "user_enc_pk",
                json.string(v4_afk_auth.b64url_encode(p.user_enc_pk)),
              ),
              #(
                "user_sign_pk",
                json.string(v4_afk_auth.b64url_encode(p.user_sign_pk)),
              ),
              #(
                "recovery_sign_pk",
                json.string(v4_afk_auth.b64url_encode(p.recovery_sign_pk)),
              ),
            ])
          }),
        ),
      ])
  }
  json.object(fields)
}

fn member_decoder() -> Decoder(Member) {
  use sub <- decode.field("sub", decode.string)
  use role <- decode.field("role", decode.string)
  use key_version <- decode.field("key_version", decode.int)
  use enc_hash <- decode.field("user_enc_pk_hash", decode.string)
  use sign_hash <- decode.field("user_sign_pk_hash", decode.string)
  use rec_hash <- decode.field("recovery_sign_pk_hash", decode.string)
  use sign_b64 <- decode.field("user_sign_pk", decode.string)
  case v4_afk_auth.b64url_decode(sign_b64) {
    Ok(pk) -> {
      let member =
        Member(
          sub:,
          role:,
          user_enc_pk_hash: enc_hash,
          user_sign_pk_hash: sign_hash,
          recovery_sign_pk_hash: rec_hash,
          user_sign_pk: pk,
          key_version:,
        )
      case valid_member(member) {
        True -> decode.success(member)
        False -> decode.failure(member, "invalid_member")
      }
    }
    Error(_) ->
      decode.failure(Member("", "", "", "", "", <<>>, 0), "invalid_member_pk")
  }
}

fn pin_decoder() -> Decoder(MemberPin) {
  use enc_pk_hash <- decode.field("enc_pk_hash", decode.string)
  use sign_pk_hash <- decode.field("sign_pk_hash", decode.string)
  use recovery_sign_pk_hash <- decode.field(
    "recovery_sign_pk_hash",
    decode.string,
  )
  use key_version <- decode.field("key_version", decode.int)
  case key_version >= 1 {
    True ->
      decode.success(MemberPin(
        enc_pk_hash:,
        sign_pk_hash:,
        recovery_sign_pk_hash:,
        key_version:,
      ))
    False -> decode.failure(MemberPin("", "", "", 0), "invalid_pin_key_version")
  }
}

fn int_map_json(m: Dict(Int, String)) -> Json {
  json.object(
    list.map(dict.to_list(m), fn(row) {
      #(int.to_string(row.0), json.string(row.1))
    }),
  )
}

fn decode_int_hash_map(
  raw: Dict(String, String),
  max_key: Option(Int),
) -> Result(Dict(Int, String), Nil) {
  dict.fold(raw, Ok(dict.new()), fn(acc_res, k, v) {
    use acc <- result.try(acc_res)
    use i <- result.try(int.parse(k))
    let in_range = case max_key {
      None -> i >= 0
      Some(hi) -> i >= 0 && i < hi
    }
    case int.to_string(i) == k && in_range && v4_afk_auth.valid_hex(v, 64) {
      True -> Ok(dict.insert(acc, i, v))
      False -> Error(Nil)
    }
  })
}

fn ver_shard_hashes_json(m: Dict(Int, String)) -> Json {
  json.object(
    list.map(int_range_inclusive(0, ver_shard_count - 1), fn(bucket) {
      let val = case dict.get(m, bucket) {
        Ok(h) -> json.string(h)
        Error(_) -> json.null()
      }
      #(int.to_string(bucket), val)
    }),
  )
}

fn int_range_inclusive(lo: Int, hi: Int) -> List(Int) {
  case lo > hi {
    True -> []
    False -> [lo, ..int_range_inclusive(lo + 1, hi)]
  }
}

fn decode_ver_shard_hashes(
  raw: Dict(String, Option(String)),
) -> Result(Dict(Int, String), Nil) {
  case dict.size(raw) == ver_shard_count {
    False -> Error(Nil)
    True ->
      dict.fold(raw, Ok(dict.new()), fn(acc_res, k, opt_v) {
        use acc <- result.try(acc_res)
        use i <- result.try(int.parse(k))
        case int.to_string(i) == k && i >= 0 && i < ver_shard_count {
          False -> Error(Nil)
          True ->
            case opt_v {
              None -> Ok(acc)
              Some(h) ->
                case v4_afk_auth.valid_hex(h, 64) {
                  True -> Ok(dict.insert(acc, i, h))
                  False -> Error(Nil)
                }
            }
        }
      })
  }
}

fn all_pages_present(page_hashes: Dict(Int, String), max_page: Int) -> Bool {
  case max_page < 0 {
    True -> True
    False ->
      list.all(int_range_inclusive(0, max_page), fn(p) {
        dict.has_key(page_hashes, p)
      })
  }
}

fn encode_ref_page(
  page_idx: Int,
  entries: Dict(Int, String),
) -> Result(BitArray, StoreError) {
  let rows =
    dict.to_list(entries)
    |> list.sort(fn(a, b) { int.compare(a.0, b.0) })
  use body_parts <- result.map(
    list.try_map(rows, fn(row) {
      case
        row.0 >= 1
        && ref_page_index(row.0) == page_idx
        && v4_afk_auth.valid_hex(row.1, 64)
      {
        False -> Error(StorageUnavailable)
        True ->
          case crypto_kit.hex_decode(row.1) {
            Ok(raw_digest) ->
              case bit_array.byte_size(raw_digest) == 32 {
                True ->
                  Ok(
                    bit_array.concat([
                      cbor_head(4, 2),
                      cbor_head(0, row.0),
                      cbor_bytes(raw_digest),
                    ]),
                  )
                False -> Error(StorageUnavailable)
              }
            Error(_) -> Error(StorageUnavailable)
          }
      }
    }),
  )
  bit_array.concat([
    cbor_head(4, 3),
    cbor_head(0, 1),
    cbor_head(0, page_idx),
    cbor_head(4, list.length(rows)),
    ..body_parts
  ])
}

fn decode_ref_page(
  bytes: BitArray,
  expected_page_idx: Int,
) -> Result(Dict(Int, String), Nil) {
  use root <- result.try(read_cbor_exact(bytes))
  case root {
    CArray([CUint(1), CUint(page_idx), CArray(rows)])
      if page_idx == expected_page_idx
    -> parse_ref_page_rows(rows, expected_page_idx, dict.new())
    _ -> Error(Nil)
  }
}

fn parse_ref_page_rows(
  rows: List(CborVal),
  expected_page_idx: Int,
  acc: Dict(Int, String),
) -> Result(Dict(Int, String), Nil) {
  case rows {
    [] -> Ok(acc)
    [CArray([CUint(idx), CBytes(raw_digest)]), ..rest] ->
      case
        idx >= 1
        && ref_page_index(idx) == expected_page_idx
        && bit_array.byte_size(raw_digest) == 32
        && !dict.has_key(acc, idx)
      {
        False -> Error(Nil)
        True -> {
          let hex = crypto_kit.hex_encode(raw_digest)
          parse_ref_page_rows(
            rest,
            expected_page_idx,
            dict.insert(acc, idx, hex),
          )
        }
      }
    _ -> Error(Nil)
  }
}

fn read_ref_page(
  storage: Storage,
  vault_id: String,
  page_idx: Int,
  page_hashes: Dict(Int, String),
  page_path_fn: fn(String, String) -> String,
) -> Result(Dict(Int, String), StoreError) {
  case dict.get(page_hashes, page_idx) {
    Error(_) -> Ok(dict.new())
    Ok(page_hash) ->
      case v4_afk_auth.valid_hex(page_hash, 64) {
        False -> Error(StorageUnavailable)
        True -> {
          use obj <- result.try(
            storage.read_object(page_path_fn(vault_id, page_hash))
            |> result.map_error(fn(err) {
              case err {
                port.NotFound -> StorageUnavailable
                other -> map_put_error(other)
              }
            }),
          )
          case v4_afk_auth.sha256_hex(obj.bytes) == page_hash {
            False -> Error(StorageUnavailable)
            True ->
              decode_ref_page(obj.bytes, page_idx)
              |> result.replace_error(StorageUnavailable)
          }
        }
      }
  }
}

fn stage_ref_page_update(
  storage: Storage,
  vault_id: String,
  page_hashes: Dict(Int, String),
  index: Int,
  entry_hash: String,
  page_path_fn: fn(String, String) -> String,
) -> Result(Dict(Int, String), StoreError) {
  let page_idx = ref_page_index(index)
  // Refuse to start from empty if an earlier entry already belonged to this page.
  use _ <- result.try(
    case
      index > 1
      && ref_page_index(index - 1) == page_idx
      && !dict.has_key(page_hashes, page_idx)
    {
      True -> Error(StorageUnavailable)
      False -> Ok(Nil)
    },
  )
  use page_entries <- result.try(read_ref_page(
    storage,
    vault_id,
    page_idx,
    page_hashes,
    page_path_fn,
  ))
  let updated = dict.insert(page_entries, index, entry_hash)
  use page_bytes <- result.try(encode_ref_page(page_idx, updated))
  let page_hash = v4_afk_auth.sha256_hex(page_bytes)
  use _ <- result.map(put_immutable_cas(
    storage,
    page_path_fn(vault_id, page_hash),
    page_bytes,
    max_index_cas_retries,
  ))
  dict.insert(page_hashes, page_idx, page_hash)
}

// --- Immutable paged binary hash-prefix trie per version shard (P0-N1) ---
// Leaf node:   [1, bucket, [[item_id, field_key, ver, epoch], ...]] (<= 1,024 rows, <= 5,124 CBOR items)
// Branch node: [2, bucket, depth, left_hash32_or_null, right_hash32_or_null] (5 CBOR items)

type VerTrieNode {
  VerLeaf(Dict(#(String, String), #(Int, Int)))
  VerBranch(left: Option(String), right: Option(String))
}

fn ver_key_hash(item_id: String, field_key: String) -> BitArray {
  crypto_kit.sha256(bit_array.from_string(item_id <> ":" <> field_key))
}

// Byte 0's low bits select the bucket (% 64). Use bits 8..255 for trie splits.
fn ver_hash_bit(digest: BitArray, depth: Int) -> Int {
  let bit_pos = 8 + depth
  case digest {
    <<_:bits-size(bit_pos), b:1, _:bits>> -> b
    _ -> 0
  }
}

fn encode_opt_hash32(opt: Option(String)) -> Result(BitArray, StoreError) {
  case opt {
    None -> Ok(<<0xf6>>)
    Some(hex) ->
      case v4_afk_auth.valid_hex(hex, 64), crypto_kit.hex_decode(hex) {
        True, Ok(raw) ->
          case bit_array.byte_size(raw) == 32 {
            True -> Ok(cbor_bytes(raw))
            False -> Error(StorageUnavailable)
          }
        _, _ -> Error(StorageUnavailable)
      }
  }
}

fn decode_opt_hash32(val: CborVal) -> Result(Option(String), Nil) {
  case val {
    CNull -> Ok(None)
    CBytes(raw) ->
      case bit_array.byte_size(raw) == 32 {
        True -> Ok(Some(crypto_kit.hex_encode(raw)))
        False -> Error(Nil)
      }
    _ -> Error(Nil)
  }
}

fn encode_ver_leaf(
  bucket: Int,
  entries: Dict(#(String, String), #(Int, Int)),
) -> Result(BitArray, StoreError) {
  case dict.size(entries) > ver_page_max_rows {
    True -> Error(InvalidInput("version_shard_page_overflow"))
    False -> {
      let rows =
        dict.to_list(entries)
        |> list.sort(fn(a, b) {
          case string.compare(a.0.0, b.0.0) {
            order.Eq -> string.compare(a.0.1, b.0.1)
            other -> other
          }
        })
      let body_parts =
        list.map(rows, fn(row) {
          bit_array.concat([
            cbor_head(4, 4),
            cbor_text(row.0.0),
            cbor_text(row.0.1),
            cbor_head(0, row.1.0),
            cbor_head(0, row.1.1),
          ])
        })
      let bytes =
        bit_array.concat([
          cbor_head(4, 3),
          cbor_head(0, 1),
          cbor_head(0, bucket),
          cbor_head(4, list.length(rows)),
          ..body_parts
        ])
      // Self-check every published node with the exact reader budget so no
      // unreadable object can ever be committed to a head pointer.
      case decode_ver_node(bytes, bucket, 0) {
        Ok(VerLeaf(_)) -> Ok(bytes)
        _ -> Error(InvalidInput("version_shard_encode_error"))
      }
    }
  }
}

fn encode_ver_branch(
  bucket: Int,
  depth: Int,
  left: Option(String),
  right: Option(String),
) -> Result(BitArray, StoreError) {
  use l_cbor <- result.try(encode_opt_hash32(left))
  use r_cbor <- result.try(encode_opt_hash32(right))
  let bytes =
    bit_array.concat([
      cbor_head(4, 5),
      cbor_head(0, 2),
      cbor_head(0, bucket),
      cbor_head(0, depth),
      l_cbor,
      r_cbor,
    ])
  case decode_ver_node(bytes, bucket, depth) {
    Ok(VerBranch(_, _)) -> Ok(bytes)
    _ -> Error(InvalidInput("version_shard_encode_error"))
  }
}

fn decode_ver_node(
  bytes: BitArray,
  expected_bucket: Int,
  expected_depth: Int,
) -> Result(VerTrieNode, Nil) {
  use root <- result.try(read_cbor_exact(bytes))
  case root {
    CArray([CUint(1), CUint(bucket), CArray(rows)])
      if bucket == expected_bucket
    ->
      parse_ver_shard_rows(rows, expected_bucket, dict.new())
      |> result.map(VerLeaf)
    CArray([CUint(2), CUint(bucket), CUint(depth), l_val, r_val])
      if bucket == expected_bucket
      && depth == expected_depth
      && depth < max_ver_trie_depth
    -> {
      use left <- result.try(decode_opt_hash32(l_val))
      use right <- result.try(decode_opt_hash32(r_val))
      Ok(VerBranch(left:, right:))
    }
    _ -> Error(Nil)
  }
}

fn parse_ver_shard_rows(
  rows: List(CborVal),
  expected_bucket: Int,
  acc: Dict(#(String, String), #(Int, Int)),
) -> Result(Dict(#(String, String), #(Int, Int)), Nil) {
  case rows {
    [] -> Ok(acc)
    [
      CArray([CText(item_id), CText(field_key), CUint(ver), CUint(epoch)]),
      ..rest
    ] -> {
      let key = #(item_id, field_key)
      case
        v4_afk_auth.valid_ident(item_id)
        && v4_afk_auth.valid_ident(field_key)
        && ver >= 1
        && epoch >= 1
        && version_shard_bucket(item_id, field_key) == expected_bucket
        && !dict.has_key(acc, key)
      {
        False -> Error(Nil)
        True ->
          parse_ver_shard_rows(
            rest,
            expected_bucket,
            dict.insert(acc, key, #(ver, epoch)),
          )
      }
    }
    _ -> Error(Nil)
  }
}

fn read_ver_node(
  storage: Storage,
  vault_id: String,
  bucket: Int,
  depth: Int,
  node_hash_opt: Option(String),
) -> Result(VerTrieNode, StoreError) {
  case node_hash_opt {
    None -> Ok(VerLeaf(dict.new()))
    Some(node_hash) ->
      case v4_afk_auth.valid_hex(node_hash, 64) {
        False -> Error(StorageUnavailable)
        True -> {
          use obj <- result.try(
            storage.read_object(vault_ver_shard_path(
              vault_id,
              bucket,
              node_hash,
            ))
            |> result.map_error(fn(err) {
              case err {
                port.NotFound -> StorageUnavailable
                other -> map_put_error(other)
              }
            }),
          )
          case v4_afk_auth.sha256_hex(obj.bytes) == node_hash {
            False -> Error(StorageUnavailable)
            True ->
              decode_ver_node(obj.bytes, bucket, depth)
              |> result.replace_error(StorageUnavailable)
          }
        }
      }
  }
}

type VerTriePlan {
  PlanLeaf(bucket: Int, entries: Dict(#(String, String), #(Int, Int)))
  PlanBranch(
    bucket: Int,
    depth: Int,
    left: Option(VerTriePlan),
    right: Option(VerTriePlan),
    keep_left: Option(String),
    keep_right: Option(String),
  )
}

fn plan_ver_trie_update(
  storage: Storage,
  vault_id: String,
  bucket: Int,
  depth: Int,
  node_hash_opt: Option(String),
  records: List(CommitRecord),
) -> Result(#(VerTriePlan, List(#(Int, Int))), StoreError) {
  use node <- result.try(read_ver_node(
    storage,
    vault_id,
    bucket,
    depth,
    node_hash_opt,
  ))
  case node {
    VerLeaf(rows) -> {
      use #(updated, deltas) <- result.try(
        apply_bucket_versions(rows, records, []),
      )
      case dict.size(updated) <= ver_page_max_rows {
        True -> Ok(#(PlanLeaf(bucket:, entries: updated), deltas))
        False ->
          split_leaf_plan(bucket, depth, updated)
          |> result.map(fn(plan) { #(plan, deltas) })
      }
    }
    VerBranch(left_opt, right_opt) -> {
      let #(left_recs, right_recs) =
        list.partition(records, fn(r) {
          ver_hash_bit(ver_key_hash(r.item_id, r.field_key), depth) == 0
        })
      use #(left_plan, left_deltas) <- result.try(case left_recs {
        [] -> Ok(#(None, []))
        _ ->
          plan_ver_trie_update(
            storage,
            vault_id,
            bucket,
            depth + 1,
            left_opt,
            left_recs,
          )
          |> result.map(fn(pair) { #(Some(pair.0), pair.1) })
      })
      use #(right_plan, right_deltas) <- result.map(case right_recs {
        [] -> Ok(#(None, []))
        _ ->
          plan_ver_trie_update(
            storage,
            vault_id,
            bucket,
            depth + 1,
            right_opt,
            right_recs,
          )
          |> result.map(fn(pair) { #(Some(pair.0), pair.1) })
      })
      #(
        PlanBranch(
          bucket:,
          depth:,
          left: left_plan,
          right: right_plan,
          keep_left: left_opt,
          keep_right: right_opt,
        ),
        list.append(left_deltas, right_deltas),
      )
    }
  }
}

fn split_leaf_plan(
  bucket: Int,
  depth: Int,
  entries: Dict(#(String, String), #(Int, Int)),
) -> Result(VerTriePlan, StoreError) {
  case depth >= max_ver_trie_depth {
    True -> Error(InvalidInput("version_shard_depth_exceeded"))
    False -> {
      let #(left_entries, right_entries) =
        dict.fold(entries, #(dict.new(), dict.new()), fn(acc, k, v) {
          case ver_hash_bit(ver_key_hash(k.0, k.1), depth) {
            0 -> #(dict.insert(acc.0, k, v), acc.1)
            _ -> #(acc.0, dict.insert(acc.1, k, v))
          }
        })
      use left_plan <- result.try(case dict.size(left_entries) {
        0 -> Ok(None)
        n if n <= ver_page_max_rows ->
          Ok(Some(PlanLeaf(bucket:, entries: left_entries)))
        _ ->
          split_leaf_plan(bucket, depth + 1, left_entries) |> result.map(Some)
      })
      use right_plan <- result.map(case dict.size(right_entries) {
        0 -> Ok(None)
        n if n <= ver_page_max_rows ->
          Ok(Some(PlanLeaf(bucket:, entries: right_entries)))
        _ ->
          split_leaf_plan(bucket, depth + 1, right_entries) |> result.map(Some)
      })
      PlanBranch(
        bucket:,
        depth:,
        left: left_plan,
        right: right_plan,
        keep_left: None,
        keep_right: None,
      )
    }
  }
}

fn write_ver_trie_plan(
  storage: Storage,
  vault_id: String,
  plan: VerTriePlan,
) -> Result(String, StoreError) {
  case plan {
    PlanLeaf(bucket, entries) -> {
      use bytes <- result.try(encode_ver_leaf(bucket, entries))
      let digest = v4_afk_auth.sha256_hex(bytes)
      use _ <- result.map(put_immutable_cas(
        storage,
        vault_ver_shard_path(vault_id, bucket, digest),
        bytes,
        max_index_cas_retries,
      ))
      digest
    }
    PlanBranch(bucket, depth, left_plan, right_plan, keep_left, keep_right) -> {
      use next_left <- result.try(case left_plan {
        None -> Ok(keep_left)
        Some(lp) ->
          write_ver_trie_plan(storage, vault_id, lp) |> result.map(Some)
      })
      use next_right <- result.try(case right_plan {
        None -> Ok(keep_right)
        Some(rp) ->
          write_ver_trie_plan(storage, vault_id, rp) |> result.map(Some)
      })
      use bytes <- result.try(encode_ver_branch(
        bucket,
        depth,
        next_left,
        next_right,
      ))
      let digest = v4_afk_auth.sha256_hex(bytes)
      use _ <- result.map(put_immutable_cas(
        storage,
        vault_ver_shard_path(vault_id, bucket, digest),
        bytes,
        max_index_cas_retries,
      ))
      digest
    }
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
    #("min_retained_epoch", json.int(head.min_retained_epoch)),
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
              #(
                "recovery_sign_pk_hash",
                json.string(row.1.recovery_sign_pk_hash),
              ),
              #("key_version", json.int(row.1.key_version)),
            ]),
          )
        }),
      ),
    ),
    #(
      "member_key_versions",
      json.object(
        list.map(dict.to_list(head.member_key_versions), fn(row) {
          #(row.0, json.int(row.1))
        }),
      ),
    ),
    #(
      "member_event_seqs",
      json.object(
        list.map(dict.to_list(head.member_event_seqs), fn(row) {
          #(row.0, json.int(row.1))
        }),
      ),
    ),
    #("manifest_page_hashes", int_map_json(head.manifest_page_hashes)),
    #("log_page_hashes", int_map_json(head.log_page_hashes)),
    #("ver_shard_hashes", ver_shard_hashes_json(head.ver_shard_hashes)),
    #("epoch_live_counts", int_int_map_json(head.epoch_live_counts)),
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
  use text <- result.try(
    bit_array.to_string(raw)
    |> result.replace_error(InvalidInput("invalid_head")),
  )
  let decoder = {
    use v <- decode.field("v", decode.int)
    use vault_id <- decode.field("vault_id", decode.string)
    use vault_nonce <- decode.optional_field("vault_nonce", "", decode.string)
    use creator_sub <- decode.optional_field("creator_sub", "", decode.string)
    use seq <- decode.field("seq", decode.int)
    use epoch <- decode.field("epoch", decode.int)
    use min_retained_epoch <- decode.optional_field(
      "min_retained_epoch",
      1,
      decode.int,
    )
    use manifest_rev <- decode.field("manifest_rev", decode.int)
    use manifest_hash <- decode.field("manifest_hash", decode.string)
    use generation <- decode.field("generation", decode.string)
    use org_id <- decode.field("org_id", decode.optional(decode.string))
    use rekey_pending <- decode.field("rekey_pending", decode.bool)
    use members <- decode.field("members", decode.list(member_decoder()))
    use removed_members <- decode.field(
      "removed_members",
      decode.list(decode.string),
    )
    use pending_removals <- decode.optional_field(
      "pending_removals",
      [],
      decode.list(decode.string),
    )
    use pinned_keys <- decode.optional_field(
      "pinned_keys",
      dict.new(),
      decode.dict(decode.string, pin_decoder()),
    )
    use member_key_versions <- decode.optional_field(
      "member_key_versions",
      dict.new(),
      decode.dict(decode.string, decode.int),
    )
    use member_event_seqs <- decode.optional_field(
      "member_event_seqs",
      dict.new(),
      decode.dict(decode.string, decode.int),
    )
    use manifest_pages_raw <- decode.field(
      "manifest_page_hashes",
      decode.dict(decode.string, decode.string),
    )
    use log_pages_raw <- decode.field(
      "log_page_hashes",
      decode.dict(decode.string, decode.string),
    )
    use ver_shards_raw <- decode.field(
      "ver_shard_hashes",
      decode.dict(decode.string, decode.optional(decode.string)),
    )
    use epoch_counts_raw <- decode.optional_field(
      "epoch_live_counts",
      dict.new(),
      decode.dict(decode.string, decode.int),
    )
    case
      v == 4
      && seq >= 0
      && epoch >= 1
      && min_retained_epoch >= 1
      && min_retained_epoch <= epoch
      && manifest_rev >= 1
      && v4_afk_auth.valid_hex(vault_id, 32)
      && v4_afk_auth.valid_hex(manifest_hash, 64),
      decode_int_hash_map(manifest_pages_raw, None),
      decode_int_hash_map(log_pages_raw, None),
      decode_ver_shard_hashes(ver_shards_raw),
      decode_int_int_map(epoch_counts_raw)
    {
      True,
        Ok(manifest_page_hashes),
        Ok(log_page_hashes),
        Ok(ver_shard_hashes),
        Ok(epoch_live_counts)
      -> {
        let log_ok =
          seq == 0 || all_pages_present(log_page_hashes, ref_page_index(seq))
        let man_ok =
          all_pages_present(manifest_page_hashes, ref_page_index(manifest_rev))
        case log_ok && man_ok {
          True ->
            decode.success(VaultHead(
              vault_id:,
              vault_nonce:,
              creator_sub:,
              seq:,
              epoch:,
              min_retained_epoch:,
              manifest_rev:,
              manifest_hash:,
              generation:,
              org_id:,
              rekey_pending:,
              members:,
              removed_members:,
              pending_removals:,
              pinned_keys:,
              member_key_versions:,
              member_event_seqs:,
              manifest_page_hashes:,
              log_page_hashes:,
              ver_shard_hashes:,
              epoch_live_counts:,
            ))
          False ->
            decode.failure(
              VaultHead(
                "",
                "",
                "",
                0,
                0,
                1,
                0,
                "",
                "",
                None,
                False,
                [],
                [],
                [],
                dict.new(),
                dict.new(),
                dict.new(),
                dict.new(),
                dict.new(),
                dict.new(),
                dict.new(),
              ),
              "invalid_head",
            )
        }
      }
      _, _, _, _, _ ->
        decode.failure(
          VaultHead(
            "",
            "",
            "",
            0,
            0,
            1,
            0,
            "",
            "",
            None,
            False,
            [],
            [],
            [],
            dict.new(),
            dict.new(),
            dict.new(),
            dict.new(),
            dict.new(),
            dict.new(),
            dict.new(),
          ),
          "invalid_head",
        )
    }
  }
  json.parse(text, decoder)
  |> result.replace_error(InvalidInput("invalid_head"))
}

fn encode_manifest_entry(entry: ManifestEntry) -> BitArray {
  json.object([
    #(
      "manifest_cbor",
      json.string(v4_afk_auth.b64url_encode(entry.manifest_cbor)),
    ),
    #("author_sub", json.string(entry.author_sub)),
    #(
      "author_signature",
      json.string(v4_afk_auth.b64url_encode(entry.author_signature)),
    ),
    #("succession", json.bool(entry.succession)),
    #("rotation_proof", case entry.rotation_proof {
      Some(p) -> rotation_proof_json(p)
      None -> json.null()
    }),
  ])
  |> json.to_string
  |> bit_array.from_string
}

fn decode_manifest_entry(raw: BitArray) -> Result(ManifestEntry, StoreError) {
  use text <- result.try(
    bit_array.to_string(raw)
    |> result.replace_error(InvalidInput("invalid_manifest_entry")),
  )
  let decoder = {
    use cbor_b64 <- decode.field("manifest_cbor", decode.string)
    use author_sub <- decode.field("author_sub", decode.string)
    use sig_b64 <- decode.field("author_signature", decode.string)
    use succession <- decode.optional_field("succession", False, decode.bool)
    use rotation_proof <- decode.optional_field(
      "rotation_proof",
      None,
      decode.optional(rotation_proof_decoder()),
    )
    decode.success(#(cbor_b64, author_sub, sig_b64, succession, rotation_proof))
  }
  use #(cbor_b64, author_sub, sig_b64, succession, rotation_proof) <- result.try(
    json.parse(text, decoder)
    |> result.replace_error(InvalidInput("invalid_manifest_entry")),
  )
  use mcbor <- result.try(
    v4_afk_auth.b64url_decode(cbor_b64)
    |> result.replace_error(InvalidInput("invalid_manifest_entry")),
  )
  use sig <- result.try(
    v4_afk_auth.b64url_decode(sig_b64)
    |> result.replace_error(InvalidInput("invalid_manifest_entry")),
  )
  Ok(ManifestEntry(
    manifest_cbor: mcbor,
    author_sub:,
    author_signature: sig,
    succession:,
    rotation_proof:,
  ))
}

pub fn read_head(
  storage: Storage,
  vault_id: String,
) -> Result(#(VaultHead, String), StoreError) {
  case v4_afk_auth.valid_hex(vault_id, 32) {
    False -> Error(InvalidInput("invalid_vault_id"))
    True -> {
      use obj <- result.try(
        storage.read_object(vault_head_path(vault_id))
        |> result.map_error(map_put_error),
      )
      use head <- result.try(
        decode_head(obj.bytes) |> result.replace_error(StorageUnavailable),
      )
      case head.vault_id == vault_id {
        True -> Ok(#(head, obj.etag))
        False -> Error(StorageUnavailable)
      }
    }
  }
}

/// Resolve exactly one immutable entry in the same head used for authorization.
/// Both the immutable ref page and the entry object are SHA-256 verified against `head`.
fn read_referenced_paged(
  storage: Storage,
  vault_id: String,
  index: Int,
  high: Int,
  page_hashes: Dict(Int, String),
  page_path_fn: fn(String, String) -> String,
  entry_path_fn: fn(String, String) -> String,
) -> Result(BitArray, StoreError) {
  case index < 1 || index > high {
    True -> Error(NotFound)
    False -> {
      let page_idx = ref_page_index(index)
      // Within committed range [1, high], any missing page, entry, or object is
      // storage corruption/loss (503), never a clean 404.
      use _ <- result.try(case dict.has_key(page_hashes, page_idx) {
        True -> Ok(Nil)
        False -> Error(StorageUnavailable)
      })
      use page_entries <- result.try(read_ref_page(
        storage,
        vault_id,
        page_idx,
        page_hashes,
        page_path_fn,
      ))
      use digest <- result.try(
        dict.get(page_entries, index)
        |> result.replace_error(StorageUnavailable),
      )
      case v4_afk_auth.valid_hex(digest, 64) {
        False -> Error(StorageUnavailable)
        True -> {
          use obj <- result.try(
            storage.read_object(entry_path_fn(vault_id, digest))
            |> result.map_error(fn(err) {
              case err {
                port.NotFound -> StorageUnavailable
                other -> map_put_error(other)
              }
            }),
          )
          case v4_afk_auth.sha256_hex(obj.bytes) == digest {
            True -> Ok(obj.bytes)
            False -> Error(StorageUnavailable)
          }
        }
      }
    }
  }
}

pub fn read_manifest_at(
  storage: Storage,
  head: VaultHead,
  rev: Int,
) -> Result(ManifestEntry, StoreError) {
  use bytes <- result.try(read_referenced_paged(
    storage,
    head.vault_id,
    rev,
    head.manifest_rev,
    head.manifest_page_hashes,
    vault_manifest_page_path,
    vault_manifest_entry_path,
  ))
  decode_manifest_entry(bytes)
}

pub fn read_manifest(
  storage: Storage,
  vault_id: String,
  rev: Int,
) -> Result(ManifestEntry, StoreError) {
  case v4_afk_auth.valid_hex(vault_id, 32) && rev >= 1 {
    False -> Error(InvalidInput("invalid_manifest_ref"))
    True -> {
      use #(head, _) <- result.try(read_head(storage, vault_id))
      read_manifest_at(storage, head, rev)
    }
  }
}

pub fn read_vault_directory(
  storage: Storage,
  vault_id: String,
) -> Result(VaultDirectory, StoreError) {
  use #(head, _) <- result.try(read_head(storage, vault_id))
  read_vault_directory_at(storage, head)
}

/// Resolve the active member directory (filtered to `head.members`) and member key versions at one head.
pub fn read_vault_directory_at(
  storage: Storage,
  head: VaultHead,
) -> Result(VaultDirectory, StoreError) {
  let vault_id = head.vault_id
  use entry <- result.try(read_manifest_at(storage, head, head.manifest_rev))
  use decoded <- result.map(decode_manifest_cbor(entry.manifest_cbor))
  let members =
    list.filter_map(decoded.full_members, fn(dm) {
      case member_has_sub(head.members, dm.sub) {
        False -> Error(Nil)
        True -> {
          let kv =
            dict.get(head.member_key_versions, dm.sub)
            |> result.unwrap(dm.key_version)
          Ok(DirectoryMember(..dm, key_version: kv))
        }
      }
    })
  VaultDirectory(
    vault_id:,
    manifest_rev: head.manifest_rev,
    epoch: head.epoch,
    succession: entry.succession,
    members:,
    pending_removals: head.pending_removals,
    rotation_proof: entry.rotation_proof,
  )
}

pub fn read_log_at(
  storage: Storage,
  head: VaultHead,
  seq: Int,
) -> Result(BitArray, StoreError) {
  read_referenced_paged(
    storage,
    head.vault_id,
    seq,
    head.seq,
    head.log_page_hashes,
    vault_log_page_path,
    vault_log_entry_path,
  )
}

pub fn read_log(
  storage: Storage,
  vault_id: String,
  seq: Int,
) -> Result(BitArray, StoreError) {
  case v4_afk_auth.valid_hex(vault_id, 32) && seq >= 1 {
    False -> Error(InvalidInput("invalid_seq"))
    True -> {
      use #(head, _) <- result.try(read_head(storage, vault_id))
      read_log_at(storage, head, seq)
    }
  }
}

/// Stages a large signed manifest CBOR (e.g. 38+ members > 256 KiB) under its content hash.
pub fn stage_manifest(
  storage: Storage,
  vault_id: String,
  mcbor: BitArray,
) -> Result(String, StoreError) {
  case v4_afk_auth.valid_hex(vault_id, 32) {
    False -> Error(InvalidInput("invalid_vault_id"))
    True -> {
      use _ <- result.try(decode_manifest_cbor(mcbor))
      let digest = v4_afk_auth.sha256_hex(mcbor)
      use _ <- result.map(put_immutable_cas(
        storage,
        vault_staged_manifest_path(vault_id, digest),
        mcbor,
        max_index_cas_retries,
      ))
      digest
    }
  }
}

pub fn read_staged_manifest(
  storage: Storage,
  vault_id: String,
  digest: String,
) -> Result(BitArray, StoreError) {
  case
    v4_afk_auth.valid_hex(vault_id, 32) && v4_afk_auth.valid_hex(digest, 64)
  {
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
    dict.insert(
      acc,
      m.sub,
      MemberPin(
        m.user_enc_pk_hash,
        m.user_sign_pk_hash,
        m.recovery_sign_pk_hash,
        m.key_version,
      ),
    )
  })
}

fn key_versions_from_members(members: List(Member)) -> Dict(String, Int) {
  list.fold(members, dict.new(), fn(acc, m) {
    dict.insert(acc, m.sub, m.key_version)
  })
}

// --- Monotonic per-(org_id, sub) membership state & vault index ---

fn encode_org_member_state_with_sub(
  state: OrgMemberState,
  sub: Option(String),
) -> BitArray {
  let base = [
    #("status", json.string(state.status)),
    #("last_event_seq", json.int(state.last_event_seq)),
    #("pending_vaults", json.array(state.pending_vaults, json.string)),
  ]
  let fields = case sub {
    Some(value) -> [#("sub", json.string(value)), ..base]
    None -> base
  }
  json.object(fields)
  |> json.to_string
  |> bit_array.from_string
}

fn decode_org_member_record(
  raw: BitArray,
) -> Result(#(OrgMemberState, Option(String)), StoreError) {
  use text <- result.try(
    bit_array.to_string(raw) |> result.replace_error(StorageUnavailable),
  )
  let decoder = {
    use status <- decode.field("status", decode.string)
    use last_event_seq <- decode.field("last_event_seq", decode.int)
    use pending_vaults <- decode.optional_field(
      "pending_vaults",
      [],
      decode.list(decode.string),
    )
    use sub <- decode.optional_field(
      "sub",
      None,
      decode.optional(decode.string),
    )
    decode.success(#(
      OrgMemberState(status:, last_event_seq:, pending_vaults:),
      sub,
    ))
  }
  json.parse(text, decoder) |> result.replace_error(StorageUnavailable)
}

fn decode_org_member_state(
  raw: BitArray,
) -> Result(OrgMemberState, StoreError) {
  decode_org_member_record(raw) |> result.map(fn(pair) { pair.0 })
}

/// Lists active org members with uploaded keysets who are not yet enrolled in
/// `head.members` (and not removed / pending removal).
pub fn read_pending_enrollments_at(
  storage: Storage,
  head: VaultHead,
) -> List(PendingEnrollment) {
  case head.org_id {
    None -> []
    Some(org_id) ->
      case storage.list(org_members_path(org_id)) {
        Error(_) -> []
        Ok(entries) ->
          list.filter_map(entries, fn(entry) {
            case entry.is_dir {
              True -> Error(Nil)
              False -> {
                use obj <- result.try(
                  storage.read_object(entry.path)
                  |> result.replace_error(Nil),
                )
                use #(state, sub_opt) <- result.try(
                  decode_org_member_record(obj.bytes)
                  |> result.replace_error(Nil),
                )
                case state.status, sub_opt {
                  "active", Some(sub) ->
                    case
                      !member_has_sub(head.members, sub)
                      && !list.contains(head.pending_removals, sub)
                      && !list.contains(head.removed_members, sub)
                    {
                      False -> Error(Nil)
                      True -> {
                        use #(ks, _) <- result.try(
                          read_keyset(storage, sub)
                          |> result.replace_error(Nil),
                        )
                        use body <- result.map(
                          decode_keyset_body(ks.body_cbor)
                          |> result.replace_error(Nil),
                        )
                        PendingEnrollment(
                          sub:,
                          role: "member",
                          key_version: ks.key_version,
                          user_enc_pk: body.user_enc_pk,
                          user_sign_pk: body.user_sign_pk,
                          recovery_sign_pk: body.recovery_sign_pk,
                        )
                      }
                    }
                  _, _ -> Error(Nil)
                }
              }
            }
          })
      }
  }
}

pub fn read_org_member(
  storage: Storage,
  org_id: String,
  sub: String,
) -> Result(Option(OrgMemberState), StoreError) {
  case v4_afk_auth.valid_ident(org_id) && v4_afk_auth.valid_ident(sub) {
    False -> Error(InvalidInput("invalid_org_member"))
    True ->
      case storage.read_object(org_member_path(org_id, sub)) {
        Error(port.NotFound) -> Ok(None)
        Error(err) -> Error(map_put_error(err))
        Ok(obj) -> decode_org_member_state(obj.bytes) |> result.map(Some)
      }
  }
}

/// Conditionally applies an org membership state transition guarded by a
/// monotonic `event_seq` (tombstones preserve `last_event_seq` and
/// `pending_vaults` so concurrent replicas can never regress membership).
/// Returns `#(applied, latest_state)`.
pub fn apply_org_member_event(
  storage: Storage,
  org_id: String,
  sub: String,
  status: String,
  event_seq: Int,
) -> Result(#(Bool, OrgMemberState), StoreError) {
  case
    v4_afk_auth.valid_ident(org_id)
    && v4_afk_auth.valid_ident(sub)
    && { status == "active" || status == "invited" || status == "removed" }
    && event_seq >= 1
  {
    False -> Error(InvalidInput("invalid_org_member"))
    True ->
      apply_org_member_cas(
        storage,
        org_member_path(org_id, sub),
        org_id,
        Some(sub),
        status,
        event_seq,
        max_index_cas_retries,
      )
  }
}

fn sync_sub_org_index(
  storage: Storage,
  org_id: String,
  sub: Option(String),
  status: String,
) -> Result(Nil, StoreError) {
  case sub, status {
    Some(s), "active" ->
      update_string_set_add(
        storage,
        sub_orgs_path(s),
        org_id,
        max_index_cas_retries,
      )
    Some(s), "removed" ->
      update_string_set_remove(
        storage,
        sub_orgs_path(s),
        org_id,
        max_index_cas_retries,
      )
    _, _ -> Ok(Nil)
  }
}

fn apply_org_member_cas(
  storage: Storage,
  path: String,
  org_id: String,
  sub: Option(String),
  status: String,
  event_seq: Int,
  attempts: Int,
) -> Result(#(Bool, OrgMemberState), StoreError) {
  case storage.read_object(path) {
    Error(port.NotFound) -> {
      let next =
        OrgMemberState(status:, last_event_seq: event_seq, pending_vaults: [])
      case
        storage.put_if_none_match(
          path,
          encode_org_member_state_with_sub(next, sub),
        )
      {
        Ok(_) ->
          sync_sub_org_index(storage, org_id, sub, status)
          |> result.replace(#(True, next))
        Error(port.PreconditionFailed) if attempts > 1 ->
          apply_org_member_cas(
            storage,
            path,
            org_id,
            sub,
            status,
            event_seq,
            attempts - 1,
          )
        Error(err) -> Error(map_put_error(err))
      }
    }
    Ok(obj) -> {
      use #(current, existing_sub) <- result.try(decode_org_member_record(
        obj.bytes,
      ))
      case event_seq <= current.last_event_seq {
        True -> Ok(#(False, current))
        False -> {
          let next =
            OrgMemberState(
              status:,
              last_event_seq: event_seq,
              pending_vaults: current.pending_vaults,
            )
          let saved_sub = case sub {
            Some(_) -> sub
            None -> existing_sub
          }
          case
            storage.put_if_match(
              path,
              obj.etag,
              encode_org_member_state_with_sub(next, saved_sub),
            )
          {
            Ok(_) ->
              sync_sub_org_index(storage, org_id, saved_sub, status)
              |> result.replace(#(True, next))
            Error(port.PreconditionFailed) if attempts > 1 ->
              apply_org_member_cas(
                storage,
                path,
                org_id,
                sub,
                status,
                event_seq,
                attempts - 1,
              )
            Error(err) -> Error(map_put_error(err))
          }
        }
      }
    }
    Error(err) -> Error(map_put_error(err))
  }
}

pub fn add_org_member(
  storage: Storage,
  org_id: String,
  sub: String,
) -> Result(Nil, StoreError) {
  use current <- result.try(read_org_member(storage, org_id, sub))
  let next_seq = case current {
    Some(s) -> s.last_event_seq + 1
    None -> 1
  }
  apply_org_member_event(storage, org_id, sub, "active", next_seq)
  |> result.replace(Nil)
}

pub fn remove_org_member(
  storage: Storage,
  org_id: String,
  sub: String,
) -> Result(Nil, StoreError) {
  use current <- result.try(read_org_member(storage, org_id, sub))
  let next_seq = case current {
    Some(s) -> s.last_event_seq + 1
    None -> 1
  }
  apply_org_member_event(storage, org_id, sub, "removed", next_seq)
  |> result.replace(Nil)
}

pub fn is_org_member(
  storage: Storage,
  org_id: String,
  sub: String,
) -> Result(Bool, StoreError) {
  case read_org_member(storage, org_id, sub) {
    Ok(Some(OrgMemberState("active", _, _))) -> Ok(True)
    Ok(_) -> Ok(False)
    Error(err) -> Error(err)
  }
}

pub fn pending_intent_vault_id(entry: String) -> String {
  case string.split_once(entry, ":") {
    Ok(#(vid, _)) -> vid
    Error(_) -> entry
  }
}

pub fn pending_intents_for_vault(
  entries: List(String),
  vault_id: String,
) -> List(String) {
  list.filter(entries, fn(entry) { pending_intent_vault_id(entry) == vault_id })
}

fn new_intent_entry(vault_id: String) -> String {
  let assert Ok(id) = crypto_kit.random_url_token(12)
  vault_id <> ":" <> id
}

/// Write-ahead org intent: verifies `sub` is currently `"active"` and records
/// a unique `vault_id:intent_id` token in `pending_vaults` in one CAS so sibling
/// concurrent joins never clobber one another's slot on failure.
/// Returns `#(captured_last_event_seq, intent_entry)`.
pub fn begin_org_join_intent(
  storage: Storage,
  org_id: String,
  sub: String,
  vault_id: String,
) -> Result(#(Int, String), StoreError) {
  let intent_entry = new_intent_entry(vault_id)
  use captured_seq <- result.map(begin_org_join_cas(
    storage,
    org_member_path(org_id, sub),
    intent_entry,
    max_index_cas_retries,
  ))
  #(captured_seq, intent_entry)
}

fn begin_org_join_cas(
  storage: Storage,
  path: String,
  intent_entry: String,
  attempts: Int,
) -> Result(Int, StoreError) {
  case storage.read_object(path) {
    Error(port.NotFound) -> Error(Forbidden)
    Error(err) -> Error(map_put_error(err))
    Ok(obj) -> {
      use #(current, existing_sub) <- result.try(decode_org_member_record(
        obj.bytes,
      ))
      case current.status == "active" {
        False -> Error(Forbidden)
        True -> {
          let next =
            OrgMemberState(..current, pending_vaults: [
              intent_entry,
              ..current.pending_vaults
            ])
          case
            storage.put_if_match(
              path,
              obj.etag,
              encode_org_member_state_with_sub(next, existing_sub),
            )
          {
            Ok(_) -> Ok(current.last_event_seq)
            Error(port.PreconditionFailed) if attempts > 1 ->
              begin_org_join_cas(storage, path, intent_entry, attempts - 1)
            Error(err) -> Error(map_put_error(err))
          }
        }
      }
    }
  }
}

/// Clears only exact matching `intent_entries` from `(org_id, sub)`'s
/// `pending_vaults` without altering `status` or `last_event_seq`, returning
/// the current persisted state.
pub fn finish_org_join_intents(
  storage: Storage,
  org_id: String,
  sub: String,
  intent_entries: List(String),
) -> Result(Option(OrgMemberState), StoreError) {
  case intent_entries {
    [] -> read_org_member(storage, org_id, sub)
    _ ->
      finish_org_join_cas(
        storage,
        org_member_path(org_id, sub),
        intent_entries,
        max_index_cas_retries,
      )
  }
}

pub fn finish_org_join_intent(
  storage: Storage,
  org_id: String,
  sub: String,
  intent_entry: String,
) -> Result(Option(OrgMemberState), StoreError) {
  finish_org_join_intents(storage, org_id, sub, [intent_entry])
}

fn finish_org_join_cas(
  storage: Storage,
  path: String,
  intent_entries: List(String),
  attempts: Int,
) -> Result(Option(OrgMemberState), StoreError) {
  case storage.read_object(path) {
    Error(port.NotFound) -> Ok(None)
    Error(err) -> Error(map_put_error(err))
    Ok(obj) -> {
      use #(current, existing_sub) <- result.try(decode_org_member_record(
        obj.bytes,
      ))
      let next_pending =
        list.filter(current.pending_vaults, fn(v) {
          !list.contains(intent_entries, v)
        })
      case list.length(next_pending) == list.length(current.pending_vaults) {
        True -> Ok(Some(current))
        False -> {
          let next = OrgMemberState(..current, pending_vaults: next_pending)
          case
            storage.put_if_match(
              path,
              obj.etag,
              encode_org_member_state_with_sub(next, existing_sub),
            )
          {
            Ok(_) -> Ok(Some(next))
            Error(port.PreconditionFailed) if attempts > 1 ->
              finish_org_join_cas(storage, path, intent_entries, attempts - 1)
            Error(err) -> Error(map_put_error(err))
          }
        }
      }
    }
  }
}

fn clear_org_pending_vault(
  storage: Storage,
  org_id: String,
  sub: String,
  intent_entry: String,
) -> Nil {
  let _ = finish_org_join_intent(storage, org_id, sub, intent_entry)
  Nil
}

fn clear_started_intents(
  storage: Storage,
  org_id: String,
  started: List(#(String, String)),
) -> Nil {
  list.each(started, fn(pair) {
    clear_org_pending_vault(storage, org_id, pair.0, pair.1)
  })
}

fn begin_org_intents_all(
  storage: Storage,
  org_id: String,
  subs: List(String),
  vault_id: String,
  started: List(#(String, String)),
  seqs: Dict(String, Int),
) -> Result(#(Dict(String, Int), List(#(String, String))), StoreError) {
  case subs {
    [] -> Ok(#(seqs, started))
    [sub, ..rest] ->
      case begin_org_join_intent(storage, org_id, sub, vault_id) {
        Ok(#(seq, intent_entry)) ->
          begin_org_intents_all(
            storage,
            org_id,
            rest,
            vault_id,
            [#(sub, intent_entry), ..started],
            dict.insert(seqs, sub, seq),
          )
        Error(err) -> {
          clear_started_intents(storage, org_id, started)
          Error(err)
        }
      }
  }
}

fn reconcile_org_intents_all(
  storage: Storage,
  org_id: String,
  intents: List(#(String, String)),
  vault_id: String,
) -> Result(Bool, StoreError) {
  list.try_fold(intents, False, fn(any_removed, pair) {
    let #(sub, intent_entry) = pair
    use state_opt <- result.try(finish_org_join_intent(
      storage,
      org_id,
      sub,
      intent_entry,
    ))
    case state_opt {
      Some(OrgMemberState("active", _, _)) -> Ok(any_removed)
      Some(OrgMemberState(_, seq, _)) -> {
        use removed <- result.map(mark_member_removed_for_rekey_at(
          storage,
          vault_id,
          sub,
          seq,
        ))
        any_removed || removed
      }
      None -> {
        use removed <- result.map(mark_member_removed_for_rekey_at(
          storage,
          vault_id,
          sub,
          0,
        ))
        any_removed || removed
      }
    }
  })
}

fn decode_string_set(raw: BitArray) -> Result(List(String), StoreError) {
  bit_array.to_string(raw)
  |> result.replace_error(InvalidInput("invalid_index"))
  |> result.try(fn(t) {
    json.parse(t, decode.list(decode.string))
    |> result.replace_error(InvalidInput("invalid_index"))
  })
}

fn update_string_set_add(
  storage: Storage,
  path: String,
  item: String,
  attempts: Int,
) -> Result(Nil, StoreError) {
  case storage.read_object(path) {
    Error(port.NotFound) -> {
      let body =
        json.array([item], json.string)
        |> json.to_string
        |> bit_array.from_string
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
          let body =
            json.array([item, ..ids], json.string)
            |> json.to_string
            |> bit_array.from_string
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

fn update_string_set_remove(
  storage: Storage,
  path: String,
  item: String,
  attempts: Int,
) -> Result(Nil, StoreError) {
  case storage.read_object(path) {
    Error(port.NotFound) -> Ok(Nil)
    Ok(obj) -> {
      use ids <- result.try(decode_string_set(obj.bytes))
      case list.contains(ids, item) {
        False -> Ok(Nil)
        True -> {
          let next = list.filter(ids, fn(id) { id != item })
          let body =
            json.array(next, json.string)
            |> json.to_string
            |> bit_array.from_string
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
/// Enforces active org membership for ALL initial members (not only creator)
/// when `enforce_org_membership == True`, registers `pending_vaults` and
/// `org_vaults` before writing `head`, reconciles concurrent removals after
/// publication, and verifies active membership before returning on retry.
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
  use _ <- result.try(case decoded.org_id, decoded.members {
    None, [member] if member.sub == creator_sub -> Ok(Nil)
    None, _ -> Error(InvalidInput("invalid_personal_vault_members"))
    Some(_), _ -> Ok(Nil)
  })
  let mhash = v4_afk_auth.sha256_hex(manifest_cbor)
  use creator <- result.try(
    list.find(decoded.members, fn(m) {
      m.sub == creator_sub && m.role == "owner"
    })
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
      let member_subs = list.map(decoded.members, fn(m) { m.sub })
      // Pre-check existing vault so idempotent retry doesn't spuriously fail
      // when membership changed after creation, while blocking removed creators.
      case read_head(storage, vault_id) {
        Ok(#(existing, etag)) ->
          handle_existing_create_vault(
            storage,
            existing,
            etag,
            creator_sub,
            generation,
            mhash,
          )
        Error(StorageUnavailable) -> Error(StorageUnavailable)
        Error(OutcomeUnknown) -> Error(OutcomeUnknown)
        Error(_) -> {
          use #(member_event_seqs, started_intents) <- result.try(
            case decoded.org_id, enforce_org_membership {
              Some(org_id), True ->
                begin_org_intents_all(
                  storage,
                  org_id,
                  member_subs,
                  vault_id,
                  [],
                  dict.new(),
                )
              _, _ -> Ok(#(dict.new(), []))
            },
          )
          let cleanup_create_intents = fn() {
            case decoded.org_id, enforce_org_membership {
              Some(org_id), True ->
                clear_started_intents(storage, org_id, started_intents)
              _, _ -> Nil
            }
          }
          // Register org_vaults BEFORE publishing head so concurrent member.removed scans this vault.
          use _ <- result.try(case decoded.org_id {
            Some(org_id) ->
              case
                update_string_set_add(
                  storage,
                  org_vaults_path(org_id),
                  vault_id,
                  max_index_cas_retries,
                )
              {
                Ok(_) -> Ok(Nil)
                Error(err) -> {
                  cleanup_create_intents()
                  Error(err)
                }
              }
            None -> Ok(Nil)
          })
          let entry =
            ManifestEntry(
              manifest_cbor:,
              author_sub: creator_sub,
              author_signature: creator_signature,
              succession: False,
              rotation_proof: None,
            )
          let entry_bytes = encode_manifest_entry(entry)
          let entry_hash = v4_afk_auth.sha256_hex(entry_bytes)
          use _ <- result.try(
            case
              put_immutable_cas(
                storage,
                vault_manifest_entry_path(vault_id, entry_hash),
                entry_bytes,
                max_index_cas_retries,
              )
            {
              Ok(_) -> Ok(Nil)
              Error(err) -> {
                cleanup_create_intents()
                Error(err)
              }
            },
          )
          use manifest_page_hashes <- result.try(
            case
              stage_ref_page_update(
                storage,
                vault_id,
                dict.new(),
                1,
                entry_hash,
                vault_manifest_page_path,
              )
            {
              Ok(p) -> Ok(p)
              Error(err) -> {
                cleanup_create_intents()
                Error(err)
              }
            },
          )
          let head =
            VaultHead(
              vault_id:,
              vault_nonce: decoded.vault_nonce,
              creator_sub: decoded.creator_sub,
              seq: 0,
              epoch: 1,
              min_retained_epoch: min_retained_epoch_of(
                decoded.epoch_key_subs,
                decoded.key_epoch,
              ),
              manifest_rev: 1,
              manifest_hash: mhash,
              generation:,
              org_id: decoded.org_id,
              rekey_pending: False,
              members: decoded.members,
              removed_members: [],
              pending_removals: [],
              pinned_keys: pins_from_members(decoded.members),
              member_key_versions: key_versions_from_members(decoded.members),
              member_event_seqs:,
              manifest_page_hashes:,
              log_page_hashes: dict.new(),
              ver_shard_hashes: dict.new(),
              epoch_live_counts: dict.new(),
            )
          use head_bytes <- result.try(case encode_head_checked(head) {
            Ok(b) -> Ok(b)
            Error(err) -> {
              cleanup_create_intents()
              Error(err)
            }
          })
          use _ <- result.try(
            case index_members(storage, vault_id, decoded.members) {
              Ok(_) -> Ok(Nil)
              Error(e) -> {
                cleanup_create_intents()
                Error(e)
              }
            },
          )
          case
            storage.put_if_none_match(vault_head_path(vault_id), head_bytes)
          {
            Ok(etag) ->
              case decoded.org_id, enforce_org_membership {
                Some(org_id), True -> {
                  use any_removed <- result.try(reconcile_org_intents_all(
                    storage,
                    org_id,
                    started_intents,
                    vault_id,
                  ))
                  case any_removed {
                    False -> Ok(#(head, etag))
                    True -> read_head(storage, vault_id)
                  }
                }
                _, _ -> Ok(#(head, etag))
              }
            Error(port.PreconditionFailed) -> {
              case read_head(storage, vault_id) {
                Ok(#(existing, etag)) -> {
                  cleanup_create_intents()
                  handle_existing_create_vault(
                    storage,
                    existing,
                    etag,
                    creator_sub,
                    generation,
                    mhash,
                  )
                }
                Error(err) -> {
                  cleanup_create_intents()
                  Error(err)
                }
              }
            }
            Error(port.OutcomeUnknown(_)) ->
              // Never blind-clear pending_vaults on OutcomeUnknown: read back head first;
              // if absent/unreadable, retain intent so process_retry_vaults catches late writes.
              case read_head(storage, vault_id) {
                Ok(#(existing, existing_etag)) ->
                  case existing.generation == generation {
                    True ->
                      case decoded.org_id, enforce_org_membership {
                        Some(org_id), True -> {
                          use any_removed <- result.try(
                            reconcile_org_intents_all(
                              storage,
                              org_id,
                              started_intents,
                              vault_id,
                            ),
                          )
                          case any_removed {
                            False -> Ok(#(existing, existing_etag))
                            True -> read_head(storage, vault_id)
                          }
                        }
                        _, _ -> Ok(#(existing, existing_etag))
                      }
                    False -> {
                      cleanup_create_intents()
                      Error(VersionConflict("vault_exists"))
                    }
                  }
                Error(_) -> Error(OutcomeUnknown)
              }
            Error(err) -> {
              cleanup_create_intents()
              Error(map_put_error(err))
            }
          }
        }
      }
    }
  }
}

fn handle_existing_create_vault(
  storage: Storage,
  existing: VaultHead,
  etag: String,
  creator_sub: String,
  generation: String,
  mhash: String,
) -> Result(#(VaultHead, String), StoreError) {
  use matches_genesis <- result.try(case existing.generation == generation {
    False -> Ok(False)
    True ->
      case existing.manifest_rev == 1 && existing.manifest_hash == mhash {
        True -> Ok(True)
        False ->
          case read_manifest_at(storage, existing, 1) {
            Ok(rev1) -> Ok(v4_afk_auth.sha256_hex(rev1.manifest_cbor) == mhash)
            Error(StorageUnavailable) -> Error(StorageUnavailable)
            Error(OutcomeUnknown) -> Error(OutcomeUnknown)
            Error(_) -> Ok(False)
          }
      }
  })
  case matches_genesis {
    False -> Error(VersionConflict("vault_exists"))
    True -> {
      // Do not leak current vault head to a creator who was since removed.
      use _ <- result.try(find_active_member(existing, creator_sub))
      use _ <- result.try(case existing.org_id {
        Some(org_id) ->
          update_string_set_add(
            storage,
            org_vaults_path(org_id),
            existing.vault_id,
            max_index_cas_retries,
          )
        None -> Ok(Nil)
      })
      Ok(#(existing, etag))
    }
  }
}

pub fn list_org_vaults(
  storage: Storage,
  org_id: String,
) -> Result(List(String), StoreError) {
  case storage.read_object(org_vaults_path(org_id)) {
    Error(port.NotFound) -> Ok([])
    Error(err) -> Error(map_put_error(err))
    Ok(obj) -> decode_string_set(obj.bytes)
  }
}

pub fn find_active_member(
  head: VaultHead,
  sub: String,
) -> Result(Member, StoreError) {
  case list.contains(head.removed_members, sub) {
    True -> Error(Forbidden)
    False ->
      list.find(head.members, fn(m) { m.sub == sub })
      |> result.replace_error(Forbidden)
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
              case
                req.manifest_rev == head.manifest_rev
                && req.manifest_hash == head.manifest_hash
              {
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
                          use #(next_ver_shards, next_epoch_live_counts) <- result.try(
                            stage_record_versions_sharded(
                              storage,
                              vault_id,
                              head.epoch,
                              head.ver_shard_hashes,
                              head.epoch_live_counts,
                              req.records,
                            ),
                          )
                          let log_bytes = encode_commit_log(vault_id, req)
                          let commit_hash = v4_afk_auth.sha256_hex(log_bytes)
                          use _ <- result.try(put_immutable_cas(
                            storage,
                            vault_log_entry_path(vault_id, commit_hash),
                            log_bytes,
                            max_index_cas_retries,
                          ))
                          use next_log_pages <- result.try(
                            stage_ref_page_update(
                              storage,
                              vault_id,
                              head.log_page_hashes,
                              req.seq,
                              commit_hash,
                              vault_log_page_path,
                            ),
                          )
                          let next_head =
                            VaultHead(
                              ..head,
                              seq: req.seq,
                              log_page_hashes: next_log_pages,
                              ver_shard_hashes: next_ver_shards,
                              epoch_live_counts: next_epoch_live_counts,
                            )
                          use head_bytes <- result.try(encode_head_checked(
                            next_head,
                          ))
                          use new_etag <- result.map(
                            storage.put_if_match(
                              vault_head_path(vault_id),
                              etag,
                              head_bytes,
                            )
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

fn stage_record_versions_sharded(
  storage: Storage,
  vault_id: String,
  epoch: Int,
  shard_hashes: Dict(Int, String),
  epoch_live_counts: Dict(Int, Int),
  records: List(CommitRecord),
) -> Result(#(Dict(Int, String), Dict(Int, Int)), StoreError) {
  use _ <- result.try(validate_commit_records(
    vault_id,
    epoch,
    records,
    dict.new(),
  ))
  let grouped =
    list.fold(records, dict.new(), fn(acc, rec) {
      let bucket = version_shard_bucket(rec.item_id, rec.field_key)
      let prev = dict.get(acc, bucket) |> result.unwrap([])
      dict.insert(acc, bucket, [rec, ..prev])
    })
  // Validate and plan every touched bucket trie BEFORE writing any candidate node.
  use #(plans, all_deltas) <- result.try(
    dict.fold(grouped, Ok(#([], [])), fn(acc_res, bucket, rev_recs) {
      use #(acc_plans, acc_deltas) <- result.try(acc_res)
      let root_opt = dict.get(shard_hashes, bucket) |> option.from_result
      use #(plan, deltas) <- result.map(plan_ver_trie_update(
        storage,
        vault_id,
        bucket,
        0,
        root_opt,
        list.reverse(rev_recs),
      ))
      #([#(bucket, plan), ..acc_plans], list.append(acc_deltas, deltas))
    }),
  )
  let next_counts = apply_epoch_count_deltas(epoch_live_counts, all_deltas)
  use next_shards <- result.map(
    list.try_fold(plans, shard_hashes, fn(cur_hashes, pair) {
      let #(bucket, plan) = pair
      use root_hash <- result.map(write_ver_trie_plan(storage, vault_id, plan))
      dict.insert(cur_hashes, bucket, root_hash)
    }),
  )
  #(next_shards, next_counts)
}

fn validate_commit_records(
  vault_id: String,
  epoch: Int,
  records: List(CommitRecord),
  seen: Dict(String, Nil),
) -> Result(Nil, StoreError) {
  case records {
    [] -> Ok(Nil)
    [rec, ..rest] -> {
      let key = version_key(rec.item_id, rec.field_key)
      case
        rec.vault_id == vault_id
        && v4_afk_auth.valid_ident(rec.item_id)
        && v4_afk_auth.valid_ident(rec.field_key)
      {
        False -> Error(InvalidInput("invalid_record_id"))
        True ->
          case rec.epoch == epoch {
            False -> Error(EpochStale)
            True ->
              case dict.has_key(seen, key) {
                True -> Error(InvalidInput("duplicate_record_in_commit"))
                False ->
                  validate_commit_records(
                    vault_id,
                    epoch,
                    rest,
                    dict.insert(seen, key, Nil),
                  )
              }
          }
      }
    }
  }
}

fn apply_bucket_versions(
  versions: Dict(#(String, String), #(Int, Int)),
  records: List(CommitRecord),
  deltas: List(#(Int, Int)),
) -> Result(
  #(Dict(#(String, String), #(Int, Int)), List(#(Int, Int))),
  StoreError,
) {
  case records {
    [] -> Ok(#(versions, deltas))
    [rec, ..rest] -> {
      let key = #(rec.item_id, rec.field_key)
      let #(current, prev_epoch_opt) = case dict.get(versions, key) {
        Ok(#(v, e)) -> #(v, Some(e))
        Error(_) -> #(0, None)
      }
      case rec.base_ver < current || rec.ver <= current {
        True -> Error(RollbackDetected)
        False ->
          case rec.base_ver == current && rec.ver == current + 1 {
            False -> Error(VersionConflict("base_ver_conflict"))
            True -> {
              let next_deltas = case prev_epoch_opt {
                Some(prev_epoch) -> [
                  #(rec.epoch, 1),
                  #(prev_epoch, -1),
                  ..deltas
                ]
                None -> [#(rec.epoch, 1), ..deltas]
              }
              apply_bucket_versions(
                dict.insert(versions, key, #(rec.ver, rec.epoch)),
                rest,
                next_deltas,
              )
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
  && a.key_version == b.key_version
}

fn check_pin(head: VaultHead, member: Member) -> Result(Nil, StoreError) {
  case dict.get(head.pinned_keys, member.sub) {
    Ok(pin) ->
      case member.key_version < pin.key_version {
        True -> Error(RollbackDetected)
        False ->
          case
            pin.enc_pk_hash != member.user_enc_pk_hash
            || pin.sign_pk_hash != member.user_sign_pk_hash
            || pin.recovery_sign_pk_hash != member.recovery_sign_pk_hash
            || pin.key_version != member.key_version
          {
            True -> Error(PinnedKeyMismatch(member.sub))
            False -> Ok(Nil)
          }
      }
    Error(_) -> Ok(Nil)
  }
}

fn check_members_pinned_unchanged(
  head: VaultHead,
  members: List(Member),
) -> Result(Nil, StoreError) {
  list.try_each(members, fn(m) { check_pin(head, m) })
}

fn verify_non_target_epoch_keys_preserved(
  prev_keys: Dict(#(String, Int), String),
  next_keys: Dict(#(String, Int), String),
  target_sub: String,
  prev_epoch: Int,
  min_retained_epoch: Int,
) -> Result(Nil, StoreError) {
  let prev_ok =
    dict.fold(prev_keys, True, fn(ok, k, v) {
      case
        ok
        && k.0 != target_sub
        && k.1 >= min_retained_epoch
        && k.1 <= prev_epoch
      {
        True -> dict.get(next_keys, k) == Ok(v)
        False -> ok
      }
    })
  let next_ok =
    dict.fold(next_keys, prev_ok, fn(ok, k, v) {
      case ok && k.0 != target_sub && k.1 <= prev_epoch {
        True -> k.1 >= min_retained_epoch && dict.get(prev_keys, k) == Ok(v)
        False -> ok
      }
    })
  case next_ok {
    True -> Ok(Nil)
    False -> Error(Forbidden)
  }
}

fn verify_survivors_epoch_keys_preserved(
  prev_keys: Dict(#(String, Int), String),
  next_keys: Dict(#(String, Int), String),
  survivors: List(Member),
  prev_epoch: Int,
  min_retained_epoch: Int,
) -> Result(Nil, StoreError) {
  let prev_ok =
    dict.fold(prev_keys, True, fn(ok, k, v) {
      case
        ok
        && member_has_sub(survivors, k.0)
        && k.1 >= min_retained_epoch
        && k.1 <= prev_epoch
      {
        True -> dict.get(next_keys, k) == Ok(v)
        False -> ok
      }
    })
  let next_ok =
    dict.fold(next_keys, prev_ok, fn(ok, k, v) {
      case ok && k.1 <= prev_epoch {
        True -> k.1 >= min_retained_epoch && dict.get(prev_keys, k) == Ok(v)
        False -> ok
      }
    })
  case next_ok {
    True -> Ok(Nil)
    False -> Error(Forbidden)
  }
}

fn manifest_cbor_of(update: ManifestUpdate) -> #(String, BitArray) {
  case update {
    AutoJoin(h, c, _) -> #(h, c)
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
            case
              same_member_keys(pm, nm)
              && { allow_role_change || pm.role == nm.role }
            {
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
  let next_min_epoch =
    min_retained_epoch_of(decoded.epoch_key_subs, decoded.key_epoch)
  let min_live_epoch =
    min_live_epoch_of(head.epoch_live_counts, decoded.key_epoch)
  use _ <- result.try(
    case
      next_min_epoch >= head.min_retained_epoch
      && next_min_epoch <= min_live_epoch
    {
      True -> Ok(Nil)
      False -> Error(EpochStale)
    },
  )
  // P2-F: immutable genesis fields must never change across manifest revisions.
  let nonce_ok =
    head.vault_nonce == "" || decoded.vault_nonce == head.vault_nonce
  let creator_ok =
    head.creator_sub == "" || decoded.creator_sub == head.creator_sub
  use #(next_head, succession, rot_proof, removed_subs, org_intent) <- result.try(
    case list.is_empty(head.members), update {
      // Empty-vault re-entry (same pinned keys) after all members departed via AFK ID.
      // Marks succession=True, clears pending_removals (keeping removed_members & pins),
      // and binds member_event_seqs under write-ahead pending_vaults intent.
      True, AutoJoin(_, _, None) -> {
        use _ <- result.try(case next_min_epoch == head.min_retained_epoch {
          True -> Ok(Nil)
          False -> Error(Forbidden)
        })
        use org_id <- result.try(case head.org_id {
          Some(o) -> Ok(o)
          None -> Error(Forbidden)
        })
        use _ <- result.try(
          case list.contains(head.pending_removals, actor_sub) {
            True -> Ok(Nil)
            False -> Error(Forbidden)
          },
        )
        use active_status <- result.try(
          v4_afk_auth.read_account_status(storage, actor_sub)
          |> result.replace_error(StorageUnavailable),
        )
        use _ <- result.try(case active_status == v4_afk_auth.Active {
          True -> Ok(Nil)
          False -> Error(Forbidden)
        })
        case decoded.members {
          [returning]
            if returning.sub == actor_sub
            && returning.role == "owner"
            && decoded.key_epoch == head.epoch + 1
            && decoded.manifest_rev == next_rev
            && decoded.org_id == head.org_id
            && nonce_ok
            && creator_ok
          -> {
            use _ <- result.try(check_pin(head, returning))
            case
              v4_afk_auth.mldsa87_verify_domain(
                returning.user_sign_pk,
                <<manifest_sign_ctx:utf8>>,
                mcbor,
                author_signature,
              )
            {
              False -> Error(InvalidSignature)
              True -> {
                use #(captured_seq, intent_entry) <- result.map(
                  begin_org_join_intent(storage, org_id, actor_sub, vault_id),
                )
                let next_head =
                  VaultHead(
                    ..head,
                    seq: next_seq,
                    epoch: decoded.key_epoch,
                    min_retained_epoch: next_min_epoch,
                    manifest_rev: next_rev,
                    manifest_hash: mhash,
                    rekey_pending: False,
                    members: [returning],
                    removed_members: list.filter(head.removed_members, fn(s) {
                      s != actor_sub
                    }),
                    pending_removals: [],
                    member_key_versions: dict.insert(
                      head.member_key_versions,
                      actor_sub,
                      returning.key_version,
                    ),
                    member_event_seqs: dict.insert(
                      head.member_event_seqs,
                      actor_sub,
                      captured_seq,
                    ),
                  )
                #(
                  next_head,
                  True,
                  None,
                  [],
                  Some(#(org_id, actor_sub, intent_entry)),
                )
              }
            }
          }
          _ -> Error(InvalidInput("invalid_empty_vault_reentry"))
        }
      }
      // Empty-vault re-entry with recovery-endorsed rotated keys (single-owner vault
      // whose owner rotated via 24-word recovery while removed from the org).
      True,
        RotateMemberKeys(
          target_sub,
          new_kv,
          new_rec_pub,
          new_rec_pk_opt,
          prev_rec_pk,
          endorsement,
          next_epoch,
          _,
          _,
        )
      -> {
        use org_id <- result.try(case head.org_id {
          Some(o) -> Ok(o)
          None -> Error(Forbidden)
        })
        use _ <- result.try(
          case
            target_sub == actor_sub
            && list.contains(head.pending_removals, actor_sub)
          {
            True -> Ok(Nil)
            False -> Error(Forbidden)
          },
        )
        use active_status <- result.try(
          v4_afk_auth.read_account_status(storage, actor_sub)
          |> result.replace_error(StorageUnavailable),
        )
        use _ <- result.try(case active_status == v4_afk_auth.Active {
          True -> Ok(Nil)
          False -> Error(Forbidden)
        })
        use _ <- result.try(
          case
            decoded.key_epoch == next_epoch
            && next_epoch == head.epoch + 1
            && decoded.manifest_rev == next_rev
            && decoded.org_id == head.org_id
            && nonce_ok
            && creator_ok
          {
            True -> Ok(Nil)
            False -> Error(InvalidInput("invalid_empty_vault_reentry"))
          },
        )
        use _ <- result.try(case valid_recovery_pub(new_rec_pub) {
          True -> Ok(Nil)
          False -> Error(InvalidInput("invalid_recovery_pub"))
        })
        use pin <- result.try(
          dict.get(head.pinned_keys, actor_sub)
          |> result.replace_error(Forbidden),
        )
        let prev_kv =
          int.max(
            pin.key_version,
            dict.get(head.member_key_versions, actor_sub) |> result.unwrap(1),
          )
        use _ <- result.try(case new_kv > prev_kv {
          True -> Ok(Nil)
          False -> Error(VersionConflict("key_version_conflict"))
        })
        use _ <- result.try(
          case
            v4_afk_auth.sha256_hex(prev_rec_pk) == pin.recovery_sign_pk_hash
          {
            True -> Ok(Nil)
            False -> Error(PinnedKeyMismatch(actor_sub))
          },
        )
        let next_rec_pk = case new_rec_pk_opt {
          Some(pk) -> pk
          None -> prev_rec_pk
        }
        use _ <- result.try(
          case bit_array.byte_size(next_rec_pk) == mldsa87_pk_bytes {
            True -> Ok(Nil)
            False -> Error(InvalidInput("invalid_recovery_sign_pk"))
          },
        )
        case decoded.members, decoded.full_members {
          [returning], [returning_full]
            if returning.sub == actor_sub
            && returning.role == "owner"
            && returning_full.key_version == new_kv
          -> {
            case
              v4_afk_auth.sha256_hex(next_rec_pk)
              == returning_full.recovery_sign_pk_hash
              && verify_recovery_endorsement(
                actor_sub,
                new_kv,
                returning_full.user_sign_pk,
                returning_full.user_enc_pk,
                new_rec_pub,
                next_rec_pk,
                endorsement,
                prev_rec_pk,
              )
              && v4_afk_auth.mldsa87_verify_domain(
                returning_full.user_sign_pk,
                <<manifest_sign_ctx:utf8>>,
                mcbor,
                author_signature,
              )
            {
              False -> Error(InvalidSignature)
              True -> {
                use #(captured_seq, intent_entry) <- result.map(
                  begin_org_join_intent(storage, org_id, actor_sub, vault_id),
                )
                let pinned_keys =
                  dict.insert(
                    head.pinned_keys,
                    actor_sub,
                    MemberPin(
                      returning_full.user_enc_pk_hash,
                      returning_full.user_sign_pk_hash,
                      returning_full.recovery_sign_pk_hash,
                      new_kv,
                    ),
                  )
                let proof =
                  RotationProofRecord(
                    target_sub: actor_sub,
                    key_version: new_kv,
                    new_recovery_pub: new_rec_pub,
                    new_recovery_sign_pk: next_rec_pk,
                    prev_recovery_sign_pk: prev_rec_pk,
                    recovery_endorsement: endorsement,
                  )
                let next_head =
                  VaultHead(
                    ..head,
                    seq: next_seq,
                    epoch: next_epoch,
                    min_retained_epoch: next_min_epoch,
                    manifest_rev: next_rev,
                    manifest_hash: mhash,
                    rekey_pending: False,
                    members: [returning],
                    removed_members: list.filter(head.removed_members, fn(s) {
                      s != actor_sub
                    }),
                    pending_removals: [],
                    pinned_keys:,
                    member_key_versions: dict.insert(
                      head.member_key_versions,
                      actor_sub,
                      new_kv,
                    ),
                    member_event_seqs: dict.insert(
                      head.member_event_seqs,
                      actor_sub,
                      captured_seq,
                    ),
                  )
                #(
                  next_head,
                  True,
                  Some(proof),
                  [],
                  Some(#(org_id, actor_sub, intent_entry)),
                )
              }
            }
          }
          _, _ -> Error(InvalidInput("invalid_empty_vault_reentry"))
        }
      }
      _, _ -> {
        use actor <- result.try(find_active_member(head, actor_sub))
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
          True ->
            build_next_manifest_head(
              storage,
              head,
              actor,
              decoded,
              mcbor,
              mhash,
              next_seq,
              next_rev,
              next_min_epoch,
              update,
            )
        }
      }
    },
  )
  let entry =
    ManifestEntry(
      manifest_cbor: mcbor,
      author_sub: actor_sub,
      author_signature:,
      succession:,
      rotation_proof: rot_proof,
    )
  let entry_bytes = encode_manifest_entry(entry)
  let entry_hash = v4_afk_auth.sha256_hex(entry_bytes)
  use _ <- result.try(
    case
      put_immutable_cas(
        storage,
        vault_manifest_entry_path(vault_id, entry_hash),
        entry_bytes,
        max_index_cas_retries,
      )
    {
      Ok(_) -> Ok(Nil)
      Error(err) -> {
        case org_intent {
          Some(#(o, s, ie)) -> clear_org_pending_vault(storage, o, s, ie)
          None -> Nil
        }
        Error(err)
      }
    },
  )
  // Record a manifest-marker entry at `log_page_hashes[page][next_seq]` so seq has zero gaps.
  let marker_bytes =
    encode_manifest_log_marker(
      vault_id,
      next_seq,
      next_head.epoch,
      next_rev,
      mhash,
      actor_sub,
      succession,
    )
  let marker_hash = v4_afk_auth.sha256_hex(marker_bytes)
  use _ <- result.try(
    case
      put_immutable_cas(
        storage,
        vault_log_entry_path(vault_id, marker_hash),
        marker_bytes,
        max_index_cas_retries,
      )
    {
      Ok(_) -> Ok(Nil)
      Error(err) -> {
        case org_intent {
          Some(#(o, s, ie)) -> clear_org_pending_vault(storage, o, s, ie)
          None -> Nil
        }
        Error(err)
      }
    },
  )
  use next_manifest_pages <- result.try(
    case
      stage_ref_page_update(
        storage,
        vault_id,
        head.manifest_page_hashes,
        next_rev,
        entry_hash,
        vault_manifest_page_path,
      )
    {
      Ok(p) -> Ok(p)
      Error(err) -> {
        case org_intent {
          Some(#(o, s, ie)) -> clear_org_pending_vault(storage, o, s, ie)
          None -> Nil
        }
        Error(err)
      }
    },
  )
  use next_log_pages <- result.try(
    case
      stage_ref_page_update(
        storage,
        vault_id,
        head.log_page_hashes,
        next_seq,
        marker_hash,
        vault_log_page_path,
      )
    {
      Ok(p) -> Ok(p)
      Error(err) -> {
        case org_intent {
          Some(#(o, s, ie)) -> clear_org_pending_vault(storage, o, s, ie)
          None -> Nil
        }
        Error(err)
      }
    },
  )
  let committed =
    VaultHead(
      ..next_head,
      manifest_page_hashes: next_manifest_pages,
      log_page_hashes: next_log_pages,
    )
  use head_bytes <- result.try(
    case
      encode_head_checked(committed)
      |> result.try(fn(bytes) {
        index_members(
          storage,
          vault_id,
          list.filter(committed.members, fn(m) {
            !member_has_sub(head.members, m.sub)
          }),
        )
        |> result.replace(bytes)
      })
    {
      Ok(b) -> Ok(b)
      Error(err) -> {
        case org_intent {
          Some(#(o, s, ie)) -> clear_org_pending_vault(storage, o, s, ie)
          None -> Nil
        }
        Error(err)
      }
    },
  )
  case storage.put_if_match(vault_head_path(vault_id), etag, head_bytes) {
    Error(port.OutcomeUnknown(_)) ->
      // Never blind-clear pending_vaults on OutcomeUnknown: read back head first;
      // if etag still matches or head is unreadable, retain intent for retry reconciliation.
      case read_head(storage, vault_id) {
        Ok(#(fresh, fresh_etag))
          if fresh.manifest_rev == next_rev && fresh.manifest_hash == mhash
        ->
          case org_intent {
            None -> Ok(#(fresh, fresh_etag, succession, removed_subs))
            Some(#(org_id, target_sub, ie)) ->
              case
                reconcile_org_intents_all(
                  storage,
                  org_id,
                  [#(target_sub, ie)],
                  vault_id,
                )
              {
                Ok(False) -> Ok(#(fresh, fresh_etag, succession, removed_subs))
                Ok(True) -> {
                  use #(reconciled, rec_etag) <- result.map(read_head(
                    storage,
                    vault_id,
                  ))
                  #(reconciled, rec_etag, succession, [
                    target_sub,
                    ..removed_subs
                  ])
                }
                Error(err) -> Error(err)
              }
          }
        Ok(#(_, fresh_etag)) if fresh_etag != etag -> {
          case org_intent {
            Some(#(o, s, ie)) -> clear_org_pending_vault(storage, o, s, ie)
            None -> Nil
          }
          Error(VersionConflict("cas_conflict"))
        }
        _ -> Error(OutcomeUnknown)
      }
    Error(err) -> {
      case org_intent {
        Some(#(o, s, ie)) -> clear_org_pending_vault(storage, o, s, ie)
        None -> Nil
      }
      Error(map_put_error(err))
    }
    Ok(new_etag) ->
      case org_intent {
        None -> Ok(#(committed, new_etag, succession, removed_subs))
        Some(#(org_id, target_sub, ie)) ->
          case
            reconcile_org_intents_all(
              storage,
              org_id,
              [#(target_sub, ie)],
              vault_id,
            )
          {
            Ok(False) -> Ok(#(committed, new_etag, succession, removed_subs))
            Ok(True) -> {
              use #(fresh, fresh_etag) <- result.map(read_head(
                storage,
                vault_id,
              ))
              #(fresh, fresh_etag, succession, [target_sub, ..removed_subs])
            }
            Error(err) -> Error(err)
          }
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
  storage: Storage,
  head: VaultHead,
  actor: Member,
  decoded: DecodedManifest,
  mcbor: BitArray,
  mhash: String,
  next_seq: Int,
  next_rev: Int,
  next_min_epoch: Int,
  update: ManifestUpdate,
) -> Result(
  #(
    VaultHead,
    Bool,
    Option(RotationProofRecord),
    List(String),
    Option(#(String, String, String)),
  ),
  StoreError,
) {
  case update {
    AutoJoin(_, _, rot_proof_opt) -> {
      use _ <- result.try(require_admin_role(actor))
      use _ <- result.try(case next_min_epoch == head.min_retained_epoch {
        True -> Ok(Nil)
        False -> Error(Forbidden)
      })
      use org_id <- result.try(case head.org_id {
        Some(o) -> Ok(o)
        None -> Error(Forbidden)
      })
      use actor_in_org <- result.try(is_org_member(storage, org_id, actor.sub))
      use _ <- result.try(case actor_in_org {
        True -> Ok(Nil)
        False -> Error(Forbidden)
      })
      case
        decoded.key_epoch == head.epoch
        && list.length(decoded.members) == list.length(head.members) + 1
      {
        False -> Error(InvalidInput("invalid_auto_join"))
        True -> {
          use _ <- result.try(verify_same_existing_members_except(
            head.members,
            decoded.members,
            "",
            False,
          ))
          let added =
            list.filter(decoded.members, fn(m) {
              !member_has_sub(head.members, m.sub)
            })
          case added {
            [new_member] -> {
              use _ <- result.try(
                case new_member.role == "owner" && actor.role != "owner" {
                  True -> Error(Forbidden)
                  False -> Ok(Nil)
                },
              )
              use saved_proof <- result.try(case rot_proof_opt {
                None -> {
                  use _ <- result.map(check_pin(head, new_member))
                  None
                }
                Some(proof) -> {
                  use _ <- result.try(
                    case
                      proof.target_sub == new_member.sub
                      && valid_recovery_pub(proof.new_recovery_pub)
                      && bit_array.byte_size(proof.new_recovery_sign_pk)
                      == mldsa87_pk_bytes
                    {
                      True -> Ok(Nil)
                      False -> Error(InvalidInput("invalid_rotation_proof"))
                    },
                  )
                  use prev_pin <- result.try(
                    dict.get(head.pinned_keys, new_member.sub)
                    |> result.replace_error(InvalidInput("missing_prior_pin")),
                  )
                  let prev_kv =
                    int.max(
                      prev_pin.key_version,
                      dict.get(head.member_key_versions, new_member.sub)
                        |> result.unwrap(1),
                    )
                  use _ <- result.try(case proof.key_version > prev_kv {
                    True -> Ok(Nil)
                    False -> Error(RollbackDetected)
                  })
                  use new_full <- result.try(
                    list.find(decoded.full_members, fn(m) {
                      m.sub == new_member.sub
                    })
                    |> result.replace_error(InvalidInput(
                      "manifest_member_mismatch",
                    )),
                  )
                  use _ <- result.try(
                    case new_full.key_version == proof.key_version {
                      True -> Ok(Nil)
                      False -> Error(InvalidInput("manifest_member_mismatch"))
                    },
                  )
                  use _ <- result.try(
                    case
                      v4_afk_auth.sha256_hex(proof.prev_recovery_sign_pk)
                      == prev_pin.recovery_sign_pk_hash
                    {
                      True -> Ok(Nil)
                      False -> Error(PinnedKeyMismatch(new_member.sub))
                    },
                  )
                  use _ <- result.try(
                    case
                      v4_afk_auth.sha256_hex(proof.new_recovery_sign_pk)
                      == new_full.recovery_sign_pk_hash
                    {
                      True -> Ok(Nil)
                      False -> Error(PinnedKeyMismatch(new_member.sub))
                    },
                  )
                  case
                    verify_recovery_endorsement(
                      proof.target_sub,
                      proof.key_version,
                      new_full.user_sign_pk,
                      new_full.user_enc_pk,
                      proof.new_recovery_pub,
                      proof.new_recovery_sign_pk,
                      proof.recovery_endorsement,
                      proof.prev_recovery_sign_pk,
                    )
                  {
                    True -> Ok(Some(proof))
                    False -> Error(InvalidSignature)
                  }
                }
              })
              use prev_entry <- result.try(read_manifest_at(
                storage,
                head,
                head.manifest_rev,
              ))
              use prev_key_hashes <- result.try(
                decode_manifest_epoch_key_hashes(prev_entry.manifest_cbor),
              )
              use next_key_hashes <- result.try(
                decode_manifest_epoch_key_hashes(mcbor),
              )
              use _ <- result.try(verify_non_target_epoch_keys_preserved(
                prev_key_hashes,
                next_key_hashes,
                new_member.sub,
                head.epoch,
                head.min_retained_epoch,
              ))
              use #(captured_seq, intent_entry) <- result.map(
                begin_org_join_intent(
                  storage,
                  org_id,
                  new_member.sub,
                  head.vault_id,
                ),
              )
              let pinned_keys =
                dict.insert(
                  head.pinned_keys,
                  new_member.sub,
                  MemberPin(
                    new_member.user_enc_pk_hash,
                    new_member.user_sign_pk_hash,
                    new_member.recovery_sign_pk_hash,
                    new_member.key_version,
                  ),
                )
              let next_pending =
                list.filter(head.pending_removals, fn(s) { s != new_member.sub })
              let next_head =
                VaultHead(
                  ..head,
                  seq: next_seq,
                  min_retained_epoch: next_min_epoch,
                  manifest_rev: next_rev,
                  manifest_hash: mhash,
                  rekey_pending: !list.is_empty(next_pending),
                  members: decoded.members,
                  removed_members: list.filter(head.removed_members, fn(s) {
                    s != new_member.sub
                  }),
                  pending_removals: next_pending,
                  pinned_keys:,
                  member_key_versions: dict.insert(
                    head.member_key_versions,
                    new_member.sub,
                    new_member.key_version,
                  ),
                  member_event_seqs: dict.insert(
                    head.member_event_seqs,
                    new_member.sub,
                    captured_seq,
                  ),
                )
              #(
                next_head,
                False,
                saved_proof,
                [],
                Some(#(org_id, new_member.sub, intent_entry)),
              )
            }
            _ -> Error(InvalidInput("invalid_auto_join"))
          }
        }
      }
    }
    RoleChange(target_sub, new_role, _, _) -> {
      use _ <- result.try(require_admin_role(actor))
      use _ <- result.try(case next_min_epoch == head.min_retained_epoch {
        True -> Ok(Nil)
        False -> Error(Forbidden)
      })
      use _ <- result.try(
        case decoded.key_epoch == head.epoch && valid_role(new_role) {
          True -> Ok(Nil)
          False -> Error(InvalidInput("invalid_role_change"))
        },
      )
      use target <- result.try(
        list.find(head.members, fn(m) { m.sub == target_sub })
        |> result.replace_error(NotFound),
      )
      use _ <- result.try(
        case
          { target.role == "owner" || new_role == "owner" }
          && actor.role != "owner"
        {
          True -> Error(Forbidden)
          False -> Ok(Nil)
        },
      )
      let owner_count = list.count(head.members, fn(m) { m.role == "owner" })
      use _ <- result.try(
        case target.role == "owner" && new_role != "owner" && owner_count <= 1 {
          True -> Error(Forbidden)
          False -> Ok(Nil)
        },
      )
      use _ <- result.try(verify_same_existing_members_except(
        head.members,
        decoded.members,
        target_sub,
        False,
      ))
      use _ <- result.try(
        case list.length(decoded.members) == list.length(head.members) {
          True -> Ok(Nil)
          False -> Error(InvalidInput("manifest_member_mismatch"))
        },
      )
      case list.find(decoded.members, fn(m) { m.sub == target_sub }) {
        Ok(updated) ->
          case updated.role == new_role && same_member_keys(target, updated) {
            True -> {
              use prev_entry <- result.try(read_manifest_at(
                storage,
                head,
                head.manifest_rev,
              ))
              use prev_key_hashes <- result.try(
                decode_manifest_epoch_key_hashes(prev_entry.manifest_cbor),
              )
              use next_key_hashes <- result.try(
                decode_manifest_epoch_key_hashes(mcbor),
              )
              case prev_key_hashes == next_key_hashes {
                False -> Error(Forbidden)
                True -> {
                  let next_head =
                    VaultHead(
                      ..head,
                      seq: next_seq,
                      min_retained_epoch: head.min_retained_epoch,
                      manifest_rev: next_rev,
                      manifest_hash: mhash,
                      members: decoded.members,
                    )
                  Ok(#(next_head, False, None, [], None))
                }
              }
            }
            False -> Error(InvalidInput("manifest_member_mismatch"))
          }
        Error(_) -> Error(InvalidInput("manifest_member_mismatch"))
      }
    }
    RemoveMemberAndRekey(target_subs, promote_owner_sub, next_epoch, _, _) -> {
      use _ <- result.try(
        case
          actor.role != "owner" && next_min_epoch != head.min_retained_epoch
        {
          True -> Error(Forbidden)
          False -> Ok(Nil)
        },
      )
      use _ <- result.try(
        case decoded.key_epoch == next_epoch && next_epoch == head.epoch + 1 {
          True -> Ok(Nil)
          False -> Error(InvalidInput("invalid_rekey"))
        },
      )
      use _ <- result.try(
        case
          !list.is_empty(target_subs) && unique_strings(target_subs, dict.new())
        {
          True -> Ok(Nil)
          False -> Error(InvalidInput("invalid_targets"))
        },
      )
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
      use prev_entry <- result.try(read_manifest_at(
        storage,
        head,
        head.manifest_rev,
      ))
      use prev_decoded <- result.try(decode_manifest_cbor(
        prev_entry.manifest_cbor,
      ))
      let survivors_prev =
        list.filter(head.members, fn(m) { !list.contains(target_subs, m.sub) })
      use _ <- result.try(
        case
          list.all(prev_decoded.members, fn(m) {
            member_has_sub(survivors_prev, m.sub)
            || list.contains(target_subs, m.sub)
          })
        {
          True -> Ok(Nil)
          False -> Error(InvalidInput("missing_pending_removal_targets"))
        },
      )
      let owner_removed =
        list.any(prev_decoded.members, fn(m) {
          m.role == "owner" && !member_has_sub(survivors_prev, m.sub)
        })
      // P0-1: Emergency succession eligibility MUST be computed from current
      // active owners/admins BEFORE subtracting `target_subs` and excluding
      // members already marked in `pending_removals` by AFK ID.
      let active_owners_before =
        list.count(head.members, fn(m) {
          m.role == "owner" && !list.contains(head.pending_removals, m.sub)
        })
      let active_admins_before =
        list.count(head.members, fn(m) {
          m.role == "admin" && !list.contains(head.pending_removals, m.sub)
        })
      let remaining_owners =
        list.count(survivors_prev, fn(m) { m.role == "owner" })
      // BUG-M2: promote_owner_sub is permitted ONLY during genuine zero-owner succession.
      use _ <- result.try(case promote_owner_sub, remaining_owners > 0 {
        Some(_), True -> Error(Forbidden)
        _, _ -> Ok(Nil)
      })
      use succession <- result.try(case actor.role {
        "owner" -> Ok(False)
        "admin" ->
          case active_owners_before == 0 {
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
          // Plain member emergency succession: ONLY when NO active owner AND NO active admin remain.
          case
            active_owners_before == 0 && active_admins_before == 0,
            promote_owner_sub
          {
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
        case
          list.length(decoded.members) == list.length(survivors_prev)
          && !list.any(decoded.members, fn(m) {
            list.contains(target_subs, m.sub)
          })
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
      use prev_key_hashes <- result.try(decode_manifest_epoch_key_hashes(
        prev_entry.manifest_cbor,
      ))
      use next_key_hashes <- result.try(decode_manifest_epoch_key_hashes(mcbor))
      use _ <- result.try(verify_survivors_epoch_keys_preserved(
        prev_key_hashes,
        next_key_hashes,
        decoded.members,
        head.epoch,
        next_min_epoch,
      ))
      let next_pending =
        list.filter(head.pending_removals, fn(s) {
          !list.contains(target_subs, s)
        })
      let next_removed =
        list.fold(target_subs, head.removed_members, fn(acc, sub) {
          case list.contains(acc, sub) {
            True -> acc
            False -> [sub, ..acc]
          }
        })
      let next_head =
        VaultHead(
          ..head,
          seq: next_seq,
          epoch: next_epoch,
          min_retained_epoch: next_min_epoch,
          manifest_rev: next_rev,
          manifest_hash: mhash,
          rekey_pending: !list.is_empty(next_pending),
          members: decoded.members,
          removed_members: next_removed,
          pending_removals: next_pending,
        )
      Ok(#(next_head, succession, None, target_subs, None))
    }
    RotateMemberKeys(
      target_sub,
      new_kv,
      new_rec_pub,
      new_rec_pk_opt,
      prev_rec_pk,
      endorsement,
      next_epoch,
      _,
      _,
    ) -> {
      // Plain member may rotate their own keys; only owners may raise `min_retained_epoch`.
      use _ <- result.try(
        case
          { actor.role == "member" && actor.sub != target_sub }
          || {
            actor.role != "owner" && next_min_epoch != head.min_retained_epoch
          }
        {
          True -> Error(Forbidden)
          False -> Ok(Nil)
        },
      )
      use _ <- result.try(
        case decoded.key_epoch == next_epoch && next_epoch == head.epoch + 1 {
          True -> Ok(Nil)
          False -> Error(InvalidInput("invalid_rekey"))
        },
      )
      use _ <- result.try(case valid_recovery_pub(new_rec_pub) {
        True -> Ok(Nil)
        False -> Error(InvalidInput("invalid_recovery_pub"))
      })
      let pin_kv = case dict.get(head.pinned_keys, target_sub) {
        Ok(pin) -> pin.key_version
        Error(_) -> 1
      }
      let prev_kv =
        int.max(
          pin_kv,
          dict.get(head.member_key_versions, target_sub) |> result.unwrap(1),
        )
      use _ <- result.try(case new_kv > prev_kv {
        True -> Ok(Nil)
        False -> Error(VersionConflict("key_version_conflict"))
      })
      use target <- result.try(
        list.find(head.members, fn(m) { m.sub == target_sub })
        |> result.replace_error(NotFound),
      )
      use _ <- result.try(
        case
          v4_afk_auth.sha256_hex(prev_rec_pk) == target.recovery_sign_pk_hash
        {
          True -> Ok(Nil)
          False -> Error(PinnedKeyMismatch(target_sub))
        },
      )
      let next_rec_pk = case new_rec_pk_opt {
        Some(pk) -> pk
        None -> prev_rec_pk
      }
      use _ <- result.try(
        case bit_array.byte_size(next_rec_pk) == mldsa87_pk_bytes {
          True -> Ok(Nil)
          False -> Error(InvalidInput("invalid_recovery_sign_pk"))
        },
      )
      use _ <- result.try(
        case list.length(decoded.members) == list.length(head.members) {
          True -> Ok(Nil)
          False -> Error(InvalidInput("manifest_member_mismatch"))
        },
      )
      use _ <- result.try(verify_same_existing_members_except(
        head.members,
        decoded.members,
        target_sub,
        False,
      ))
      use updated_full <- result.try(
        list.find(decoded.full_members, fn(m) { m.sub == target_sub })
        |> result.replace_error(InvalidInput("manifest_member_mismatch")),
      )
      use _ <- result.try(case updated_full.key_version == new_kv {
        True -> Ok(Nil)
        False -> Error(InvalidInput("manifest_member_mismatch"))
      })
      use prev_entry <- result.try(read_manifest_at(
        storage,
        head,
        head.manifest_rev,
      ))
      use prev_key_hashes <- result.try(decode_manifest_epoch_key_hashes(
        prev_entry.manifest_cbor,
      ))
      use next_key_hashes <- result.try(decode_manifest_epoch_key_hashes(mcbor))
      use _ <- result.try(verify_non_target_epoch_keys_preserved(
        prev_key_hashes,
        next_key_hashes,
        target_sub,
        head.epoch,
        next_min_epoch,
      ))
      case
        updated_full.role == target.role
        && v4_afk_auth.sha256_hex(next_rec_pk)
        == updated_full.recovery_sign_pk_hash
        && verify_recovery_endorsement(
          target_sub,
          new_kv,
          updated_full.user_sign_pk,
          updated_full.user_enc_pk,
          new_rec_pub,
          next_rec_pk,
          endorsement,
          prev_rec_pk,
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
                new_kv,
              ),
            )
          let proof =
            RotationProofRecord(
              target_sub:,
              key_version: new_kv,
              new_recovery_pub: new_rec_pub,
              new_recovery_sign_pk: next_rec_pk,
              prev_recovery_sign_pk: prev_rec_pk,
              recovery_endorsement: endorsement,
            )
          let next_head =
            VaultHead(
              ..head,
              seq: next_seq,
              epoch: next_epoch,
              min_retained_epoch: next_min_epoch,
              manifest_rev: next_rev,
              manifest_hash: mhash,
              members: decoded.members,
              pinned_keys:,
              member_key_versions: dict.insert(
                head.member_key_versions,
                target_sub,
                new_kv,
              ),
            )
          Ok(#(next_head, False, Some(proof), [], None))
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
  fence_or_remove_member_at(storage, vault_id, sub, 0, False)
  |> result.map(fn(pair) { pair.0 })
}

pub fn mark_member_removed_for_rekey_at(
  storage: Storage,
  vault_id: String,
  sub: String,
  event_seq: Int,
) -> Result(Bool, StoreError) {
  fence_or_remove_member_at(storage, vault_id, sub, event_seq, False)
  |> result.map(fn(pair) { pair.0 })
}

/// Applies `member.removed` monotonically guarded by `head.member_event_seqs[sub]`.
/// When `fence_if_absent == True` (vault was listed in `pending_vaults` of an
/// in-flight join/re-entry) and `sub` is not yet in `head.members`, bumps
/// `head.member_event_seqs[sub]` via CAS so the paused join loses its CAS
/// without freezing the vault. Returns `#(removed_active_member, head_existed)`.
pub fn fence_or_remove_member_at(
  storage: Storage,
  vault_id: String,
  sub: String,
  event_seq: Int,
  fence_if_absent: Bool,
) -> Result(#(Bool, Bool), StoreError) {
  fence_or_remove_cas(
    storage,
    vault_id,
    sub,
    event_seq,
    fence_if_absent,
    max_index_cas_retries,
  )
}

fn fence_or_remove_cas(
  storage: Storage,
  vault_id: String,
  sub: String,
  event_seq: Int,
  fence_if_absent: Bool,
  attempts: Int,
) -> Result(#(Bool, Bool), StoreError) {
  case read_head(storage, vault_id) {
    Error(NotFound) -> Ok(#(False, False))
    Error(err) -> Error(err)
    Ok(#(head, etag)) -> {
      let applied_seq =
        dict.get(head.member_event_seqs, sub) |> result.unwrap(0)
      case event_seq > 0 && event_seq <= applied_seq {
        True -> Ok(#(False, True))
        False -> {
          let next_seqs = case event_seq > 0 {
            True -> dict.insert(head.member_event_seqs, sub, event_seq)
            False -> head.member_event_seqs
          }
          case list.find(head.members, fn(m) { m.sub == sub }) {
            Error(_) ->
              case fence_if_absent && event_seq > 0 {
                False -> Ok(#(False, True))
                True -> {
                  let fenced_head =
                    VaultHead(..head, member_event_seqs: next_seqs)
                  use head_bytes <- result.try(encode_head_checked(fenced_head))
                  case
                    storage.put_if_match(
                      vault_head_path(vault_id),
                      etag,
                      head_bytes,
                    )
                  {
                    Ok(_) -> Ok(#(False, True))
                    Error(port.PreconditionFailed) if attempts > 1 ->
                      fence_or_remove_cas(
                        storage,
                        vault_id,
                        sub,
                        event_seq,
                        fence_if_absent,
                        attempts - 1,
                      )
                    Error(err) -> Error(map_put_error(err))
                  }
                }
              }
            Ok(m) -> {
              let pinned_keys =
                dict.insert(
                  head.pinned_keys,
                  m.sub,
                  MemberPin(
                    m.user_enc_pk_hash,
                    m.user_sign_pk_hash,
                    m.recovery_sign_pk_hash,
                    m.key_version,
                  ),
                )
              let next_members =
                list.filter(head.members, fn(x) { x.sub != sub })
              let next_removed = case list.contains(head.removed_members, sub) {
                True -> head.removed_members
                False -> [sub, ..head.removed_members]
              }
              let next_pending = case
                list.contains(head.pending_removals, sub)
              {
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
                  member_event_seqs: next_seqs,
                )
              use head_bytes <- result.try(encode_head_checked(next_head))
              case
                storage.put_if_match(
                  vault_head_path(vault_id),
                  etag,
                  head_bytes,
                )
              {
                Ok(_) -> Ok(#(True, True))
                Error(port.PreconditionFailed) if attempts > 1 ->
                  fence_or_remove_cas(
                    storage,
                    vault_id,
                    sub,
                    event_seq,
                    fence_if_absent,
                    attempts - 1,
                  )
                Error(err) -> Error(map_put_error(err))
              }
            }
          }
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
    #(
      "author_signature",
      json.string(v4_afk_auth.b64url_encode(req.author_signature)),
    ),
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

// Register candidates before head CAS. Only the current head grants membership
// and supplies role and org. Keeping candidate IDs avoids losing a concurrent
// re-add when a delayed removal finishes after the new manifest.
fn account_vaults(sub) {
  "v4/accounts/" <> v4_afk_auth.sub_key_hash(sub) <> "/vaults.json"
}

fn index_members(storage, id, members: List(Member)) {
  list.try_fold(members, Nil, fn(_, m) {
    update_string_set_add(
      storage,
      account_vaults(m.sub),
      id,
      max_index_cas_retries,
    )
  })
}

pub fn account_org_ids(
  storage: Storage,
  sub: String,
) -> Result(List(String), StoreError) {
  use ids <- result.try(case storage.read_object(sub_orgs_path(sub)) {
    Error(port.NotFound) -> Ok([])
    Error(e) -> Error(map_put_error(e))
    Ok(obj) -> decode_string_set(obj.bytes)
  })
  list.try_fold(ids, [], fn(acc, org_id) {
    case is_org_member(storage, org_id, sub) {
      Ok(True) -> Ok([org_id, ..acc])
      Ok(False) -> Ok(acc)
      Error(e) -> Error(e)
    }
  })
  |> result.map(list.reverse)
}

pub fn active_org_ids_for_account(
  storage: Storage,
  sub: String,
  claim_org_ids: List(String),
) -> Result(List(String), StoreError) {
  use indexed <- result.try(account_org_ids(storage, sub))
  use merged <- result.try(
    list.try_fold(claim_org_ids, list.reverse(indexed), fn(acc, org_id) {
      case !v4_afk_auth.valid_ident(org_id) || list.contains(acc, org_id) {
        True -> Ok(acc)
        False ->
          case is_org_member(storage, org_id, sub) {
            Ok(True) -> Ok([org_id, ..acc])
            Ok(False) -> Ok(acc)
            Error(e) -> Error(e)
          }
      }
    }),
  )
  Ok(list.reverse(merged))
}

pub fn account_directory(storage: Storage, sub: String) {
  use ids <- result.try(case storage.read_object(account_vaults(sub)) {
    Error(port.NotFound) -> Ok([])
    Error(e) -> Error(map_put_error(e))
    Ok(obj) -> decode_string_set(obj.bytes)
  })
  list.try_fold(ids, [], fn(acc, id) {
    case read_head(storage, id) {
      Error(NotFound) -> Ok(acc)
      Error(e) -> Error(e)
      Ok(#(head, _)) ->
        case find_active_member(head, sub) {
          Error(_) -> Ok(acc)
          Ok(m) ->
            Ok([
              json.object([
                #("vault_id", json.string(id)),
                #("role", json.string(m.role)),
                #("org_id", json.nullable(head.org_id, json.string)),
              ]),
              ..acc
            ])
        }
    }
  })
}
