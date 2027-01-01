import droppass/sync_events
import droppass/v4_afk_auth
import droppass/v4_afk_events
import droppass/v4_approvals
import droppass/v4_store
import gleam/bit_array
import gleam/dict
import gleam/erlang/process
import gleam/int
import gleam/io
import gleam/json
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import open_loop/storage/port

pub fn run() -> Nil {
  afk_id_jwt_sessions_and_sidless_revoked_before()
  keyset_endorsed_cas_enc_pk_binding_and_jump_catchup()
  vault_cbor_cas_succession_rotation_38_members_and_limits()
  approvals_e2e_signed_grants_slots_bug_a1_and_outcome_unknown()
  afk_events_sse_chunk_buffer_cursor_and_retry_queue()
}

pub fn mem_storage() -> port.Storage {
  let cell = process.new_subject()
  process.send(cell, #(0, dict.new()))
  let read = fn(path) {
    let assert Ok(pair) = process.receive(cell, 0)
    process.send(cell, pair)
    dict.get(pair.1, path) |> result.replace_error(port.NotFound)
  }
  port.new(
    mode: "v4_test",
    list: fn(_) { Ok([]) },
    read: read,
    write: fn(path, condition, bytes) {
      let current = case read(path) {
        Ok(obj) -> port.Match(obj.etag)
        Error(_) -> port.Absent
      }
      case current == condition {
        False -> Error(port.PreconditionFailed)
        True -> {
          let assert Ok(#(n, objects)) = process.receive(cell, 0)
          let tag = "etag-" <> int.to_string(n + 1)
          process.send(cell, #(
            n + 1,
            dict.insert(objects, path, port.StoredObject(bytes, tag)),
          ))
          Ok(tag)
        }
      }
    },
    delete: fn(path) {
      let assert Ok(#(n, objects)) = process.receive(cell, 0)
      process.send(cell, #(n, dict.delete(objects, path)))
      Ok(Nil)
    },
    stat: fn(path) { read(path) |> result.replace(Nil) },
    upload: fn(_, _, _, _) { panic },
    download: fn(_) { panic },
    test_connection: fn() { panic },
  )
}

fn int_range(lo: Int, hi: Int) -> List(Int) {
  case lo > hi {
    True -> []
    False -> [lo, ..int_range(lo + 1, hi)]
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

fn repeat_byte(len: Int, byte: Int) -> BitArray {
  build_bytes(len, byte, <<>>)
}

fn build_bytes(rem: Int, byte: Int, acc: BitArray) -> BitArray {
  case rem <= 0 {
    True -> acc
    False ->
      case rem >= 64 {
        True ->
          build_bytes(
            rem - 64,
            byte,
            <<acc:bits, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8, byte:8>>,
          )
        False -> build_bytes(rem - 1, byte, <<acc:bits, byte:8>>)
      }
  }
}

fn hybrid_box_cbor(seed: Int) -> BitArray {
  bit_array.concat([
    cbor_head(4, 3),
    cbor_bytes(repeat_byte(1120, seed)),
    cbor_bytes(repeat_byte(12, seed + 1)),
    cbor_bytes(repeat_byte(48, seed + 2)),
  ])
}

fn valid_x25519_pub(fill: String) -> String {
  "x25519:" <> string.repeat(fill, 64)
}

type TestActor {
  TestActor(
    sub: String,
    role: String,
    enc_pk: BitArray,
    sign_pk: BitArray,
    sign_sk: BitArray,
    rec_pk: BitArray,
    rec_sk: BitArray,
  )
}

fn make_actor(sub: String, role: String, enc_seed: Int) -> TestActor {
  let assert Ok(#(sign_pk, sign_sk)) = v4_afk_auth.mldsa87_generate_key()
  let assert Ok(#(rec_pk, rec_sk)) = v4_afk_auth.mldsa87_generate_key()
  TestActor(sub:, role:, enc_pk: repeat_byte(1216, enc_seed), sign_pk:, sign_sk:, rec_pk:, rec_sk:)
}

fn build_manifest_cbor(
  nonce: String,
  org_id: Option(String),
  rev: Int,
  epoch: Int,
  creator_sub: String,
  members: List(TestActor),
  epoch_key_entries: List(#(String, Int)),
) -> BitArray {
  let org_cbor = case org_id {
    None -> <<0xf6>>
    Some(o) -> cbor_text(o)
  }
  let members_cbor =
    list.fold(members, cbor_head(4, list.length(members)), fn(acc, m) {
      bit_array.concat([
        acc,
        cbor_head(4, 7),
        cbor_text(m.sub),
        cbor_text(m.role),
        cbor_bytes(m.enc_pk),
        cbor_bytes(m.sign_pk),
        cbor_text(v4_afk_auth.sha256_hex(m.enc_pk)),
        cbor_text(v4_afk_auth.sha256_hex(m.sign_pk)),
        cbor_text(v4_afk_auth.sha256_hex(m.rec_pk)),
      ])
    })
  let keys_cbor =
    list.fold(epoch_key_entries, cbor_head(4, list.length(epoch_key_entries)), fn(acc, row) {
      bit_array.concat([acc, cbor_head(4, 3), cbor_text(row.0), cbor_head(0, row.1), hybrid_box_cbor(row.1 + 5)])
    })
  bit_array.concat([
    cbor_head(4, 9),
    cbor_head(0, 4),
    cbor_text("droppass/p4-manifest/v4"),
    cbor_text(nonce),
    org_cbor,
    cbor_head(0, rev),
    cbor_head(0, epoch),
    cbor_text(creator_sub),
    members_cbor,
    keys_cbor,
  ])
}

fn genesis_vid(nonce: String, org_id: Option(String), creator: TestActor) -> String {
  let stripped = build_manifest_cbor(nonce, org_id, 1, 1, creator.sub, [creator], [])
  string.slice(v4_afk_auth.sha256_hex(stripped), 0, 32)
}

fn sign_manifest(sk: BitArray, mcbor: BitArray) -> BitArray {
  let assert Ok(sig) = v4_afk_auth.mldsa87_sign_domain(sk, <<"droppass/p4-manifest/v4":utf8>>, mcbor)
  sig
}

fn sign_commit(sk: BitArray, vault_id: String, req: v4_store.CommitRequest) -> BitArray {
  let assert Ok(sig) =
    v4_afk_auth.mldsa87_sign_domain(sk, <<"droppass/p4-commit/v4":utf8>>, v4_store.encode_commit_cbor(vault_id, req))
  sig
}

fn sign_jwt(hdr_json: String, pay_json: String, sk: BitArray) -> String {
  let hdr_b64 = v4_afk_auth.b64url_encode(bit_array.from_string(hdr_json))
  let pay_b64 = v4_afk_auth.b64url_encode(bit_array.from_string(pay_json))
  let input = hdr_b64 <> "." <> pay_b64
  let assert Ok(sig) = v4_afk_auth.mldsa87_sign(sk, bit_array.from_string(input))
  input <> "." <> v4_afk_auth.b64url_encode(sig)
}

fn make_endorsed_keyset(
  sub: String,
  kv: Int,
  enc_pk: BitArray,
  sign_pk: BitArray,
  sign_sk: BitArray,
  rec_pub: String,
  rec_pk: BitArray,
  endorse_sk: Option(BitArray),
) -> v4_store.KeysetRecord {
  let endorsement = case endorse_sk {
    None -> <<>>
    Some(rsk) -> {
      let body = v4_store.encode_recovery_endorsement_body(sub, kv, sign_pk, enc_pk, rec_pub, rec_pk)
      let assert Ok(s) = v4_afk_auth.mldsa87_sign_domain(rsk, <<"droppass/p4-recovery-endorse/v4":utf8>>, body)
      s
    }
  }
  make_keyset_record(sub, kv, enc_pk, sign_pk, sign_sk, rec_pub, rec_pk, endorsement, kv, None)
}

fn make_keyset_record(
  sub: String, kv: Int, enc_pk: BitArray, sign_pk: BitArray, sign_sk: BitArray,
  rec_pub: String, rec_pk: BitArray, endorsement: BitArray, at_version: Int,
  transfer: Option(BitArray),
) -> v4_store.KeysetRecord {
  let #(arity, trailer) = case transfer {
    Some(proof) -> #(6, bit_array.concat([cbor_head(0, at_version), cbor_bytes(proof)]))
    None if at_version != kv -> #(5, cbor_head(0, at_version))
    None -> #(4, <<>>)
  }
  let devices =
    bit_array.concat([
      cbor_head(4, 1),
      cbor_head(4, 3),
      cbor_text("dev_a"),
      cbor_text(v4_afk_auth.sha256_hex(enc_pk)),
      hybrid_box_cbor(9),
    ])
  let body =
    bit_array.concat([
      cbor_head(4, 8),
      cbor_head(0, 4),
      cbor_text(sub),
      cbor_head(0, kv),
      cbor_bytes(enc_pk),
      cbor_bytes(sign_pk),
      cbor_head(4, arity),
      cbor_text(rec_pub),
      cbor_text("sealed-root-b64"),
      cbor_bytes(rec_pk),
      cbor_bytes(endorsement),
      trailer,
      devices,
      cbor_text("dev_a"),
    ])
  let assert Ok(sig) = v4_afk_auth.mldsa87_sign_domain(sign_sk, <<"droppass/p4-keyset/v4":utf8>>, body)
  v4_store.KeysetRecord(sub:, key_version: kv, user_sign_pk: sign_pk, recovery_pub: rec_pub, body_cbor: body, signature: sig)
}

fn afk_id_jwt_sessions_and_sidless_revoked_before() {
  let storage = mem_storage()
  let assert Ok(#(pk, sk)) = v4_afk_auth.mldsa87_generate_key()
  let jwks_json =
    "{\"keys\":[{\"kty\":\"EC\",\"alg\":\"ES256\",\"kid\":\"old\"},{\"kty\":\"AKP\",\"alg\":\"ML-DSA-87\",\"kid\":\"k1\",\"pub\":\""
    <> v4_afk_auth.b64url_encode(pk)
    <> "\"}]}"
  let assert Ok(jwks) = v4_afk_auth.parse_jwks(jwks_json)
  let cfg = v4_afk_auth.AuthConfig("https://auth.afk.surf", "https://sync.droppass.ai", jwks)

  // Future nbf rejected.
  let future_nbf = sign_jwt(
    "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
    "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_bob\",\"sid\":\"ses_f\",\"jti\":\"j_nbf\",\"iat\":1000,\"nbf\":1200,\"exp\":1300}",
    sk,
  )
  let assert Error(v4_afk_auth.InvalidToken) = v4_afk_auth.verify_afk_token(cfg, future_nbf, 1005)

  // P1-F: sid-less narrow token issued before session.revoked is revoked & blocked from exchange,
  // while a fresh token issued after the cutoff succeeds.
  let old_sidless = sign_jwt(
    "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
    "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_carol\",\"jti\":\"j_sl_1\",\"iat\":1000,\"exp\":2000}",
    sk,
  )
  let assert Ok(#(sl_bearer, _)) = v4_afk_auth.exchange_afk_token(storage, cfg, old_sidless, "dev_1", 1005)
  let assert Ok(_) =
    v4_afk_events.process_event_at(
      storage,
      v4_afk_events.AfkEvent(1, None, "session.revoked", Some("usr_carol"), Some("unknown_sid")),
      1050,
    )
  let assert Error(v4_afk_auth.RevokedSession) = v4_afk_auth.verify_session_bearer_at(storage, sl_bearer, 1055)
  let old_sidless_2 = sign_jwt(
    "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
    "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_carol\",\"jti\":\"j_sl_2\",\"iat\":1040,\"exp\":2000}",
    sk,
  )
  let assert Error(v4_afk_auth.RevokedSession) = v4_afk_auth.exchange_afk_token(storage, cfg, old_sidless_2, "dev_2", 1055)
  let fresh_sidless = sign_jwt(
    "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
    "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_carol\",\"jti\":\"j_sl_3\",\"iat\":1060,\"exp\":2000}",
    sk,
  )
  let assert Ok(_) = v4_afk_auth.exchange_afk_token(storage, cfg, fresh_sidless, "dev_3", 1065)

  // Storage failure on session read surfaces StorageFailure instead of InvalidToken.
  let broken_store = port.Storage(..storage, read_object: fn(_) { Error(port.ConnectionFailed("down")) })
  let assert Error(v4_afk_auth.StorageFailure(_)) = v4_afk_auth.verify_session_bearer_at(broken_store, sl_bearer, 1055)

  // Logout BEFORE exchange blocks later exchange with exact sid.
  let race_tok = sign_jwt(
    "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
    "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_bob\",\"sid\":\"ses_race\",\"jti\":\"j_race\",\"iat\":1000,\"exp\":1300}",
    sk,
  )
  let assert Ok(_) =
    v4_afk_events.process_event_at(
      storage,
      v4_afk_events.AfkEvent(2, None, "session.revoked", Some("usr_bob"), Some("ses_race")),
      1001,
    )
  let assert Error(v4_afk_auth.RevokedSession) =
    v4_afk_auth.exchange_afk_token(storage, cfg, race_tok, "dev_1", 1005)

  // Valid exchange + jti replay rejected + session list/expiry/revoke.
  let ok_tok = sign_jwt(
    "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
    "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_bob\",\"sid\":\"ses_ok\",\"jti\":\"j_ok\",\"iat\":1000,\"exp\":1300}",
    sk,
  )
  let assert Ok(#(bearer, session)) = v4_afk_auth.exchange_afk_token(storage, cfg, ok_tok, "dev_1", 1005)
  let assert Error(v4_afk_auth.InvalidToken) = v4_afk_auth.exchange_afk_token(storage, cfg, ok_tok, "dev_1", 1005)
  let assert Ok(_) = v4_afk_auth.verify_session_bearer_at(storage, bearer, 1010)
  let assert Error(v4_afk_auth.ExpiredSession) =
    v4_afk_auth.verify_session_bearer_at(storage, bearer, 1005 + v4_afk_auth.max_session_ttl_seconds)
  let assert Ok([listed]) = v4_afk_auth.list_active_sessions(storage, "usr_bob", 1010)
  let assert True = listed.token_hash == session.token_hash
  let assert Ok(False) = v4_afk_auth.revoke_own_session(storage, "usr_mallory", session.token_hash)
  let assert Ok(True) = v4_afk_auth.revoke_own_session(storage, "usr_bob", session.token_hash)
  let assert Error(v4_afk_auth.RevokedSession) = v4_afk_auth.verify_session_bearer_at(storage, bearer, 1010)
  io.println("v4_afk_id_jwt_sessions_and_sidless_revoked_before OK")
}

fn keyset_endorsed_cas_enc_pk_binding_and_jump_catchup() {
  // Same deterministic CBOR vector as keyset_transition_test.pion.
  let assert <<0x87, 4, 0x61, 0x73, 0x18, 0x18, 0x41, 0x61, 0x41, 0x62, 0x61, 0x72, 0x41, 0x63>> =
    v4_store.encode_recovery_endorsement_body("s", 24, <<"a":utf8>>, <<"b":utf8>>, "r", <<"c":utf8>>)
  let storage = mem_storage()
  let alice1 = make_actor("usr_alice", "owner", 11)
  let alice2 = make_actor("usr_alice", "owner", 22)
  let thief = make_actor("usr_alice", "owner", 33)
  let rec_owner = valid_x25519_pub("1")
  let rec_other = valid_x25519_pub("2")
  let rec_thief = valid_x25519_pub("3")

  // Astra P2-12: invalid recovery_pub rejected.
  let assert False = v4_store.valid_recovery_pub("x25519:not-hex")
  let assert False = v4_store.valid_recovery_pub("x25519:" <> string.repeat("f", 64))
  let assert True = v4_store.valid_recovery_pub(rec_owner)

  let no_end = make_endorsed_keyset("usr_alice", 1, alice1.enc_pk, alice1.sign_pk, alice1.sign_sk, rec_owner, alice1.rec_pk, None)
  let assert Error(v4_store.InvalidSignature) = v4_store.create_keyset(storage, no_end)
  let v1 = make_endorsed_keyset("usr_alice", 1, alice1.enc_pk, alice1.sign_pk, alice1.sign_sk, rec_owner, alice1.rec_pk, Some(alice1.rec_sk))
  let assert Error(v4_store.InvalidSignature) =
    v4_store.create_keyset(storage, v4_store.KeysetRecord(..v1, recovery_pub: rec_thief))
  let assert Ok(e1) = v4_store.create_keyset(storage, v1)

  // Dual concurrent first activation returns winner.
  let v1_dup = make_endorsed_keyset("usr_alice", 1, alice2.enc_pk, alice2.sign_pk, alice2.sign_sk, rec_other, alice2.rec_pk, Some(alice2.rec_sk))
  let assert Error(v4_store.KeysetExists(winner)) = v4_store.create_keyset(storage, v1_dup)
  let assert True = winner.recovery_pub == rec_owner

  // P2-G: endorsement binds user_enc_pk (changing enc_pk without valid endorsement fails!).
  let assert False =
    v4_store.verify_recovery_endorsement(
      "usr_alice", 2, alice2.sign_pk, thief.enc_pk, rec_owner, alice1.rec_pk,
      {
        let body = v4_store.encode_recovery_endorsement_body("usr_alice", 2, alice2.sign_pk, alice2.enc_pk, rec_owner, alice1.rec_pk)
        let assert Ok(s) = v4_afk_auth.mldsa87_sign_domain(alice1.rec_sk, <<"droppass/p4-recovery-endorse/v4":utf8>>, body)
        s
      },
      alice1.rec_pk,
    )

  // P2-J: endorsed jump v1 -> v3 succeeds; unendorsed jump v3 -> v5 fails; lost device rejected.
  let v3_jump = make_endorsed_keyset("usr_alice", 3, alice2.enc_pk, alice2.sign_pk, alice2.sign_sk, rec_owner, alice1.rec_pk, Some(alice1.rec_sk))
  let assert Ok(e3) = v4_store.update_keyset(storage, e1, v3_jump)
  let unendorsed_jump = make_endorsed_keyset("usr_alice", 5, alice2.enc_pk, alice2.sign_pk, alice2.sign_sk, rec_owner, alice1.rec_pk, None)
  let assert Error(v4_store.InvalidSignature) = v4_store.update_keyset(storage, e3, unendorsed_jump)
  let lost_v4 = make_endorsed_keyset("usr_alice", 4, thief.enc_pk, alice1.sign_pk, alice1.sign_sk, rec_thief, thief.rec_pk, None)
  let assert Error(v4_store.InvalidSignature) = v4_store.update_keyset(storage, e3, lost_v4)
  let assert Ok(prev) = v4_store.decode_keyset_body(v3_jump.body_cbor)
  let routine_v4 = make_keyset_record(
    "usr_alice", 4, alice2.enc_pk, alice2.sign_pk, alice2.sign_sk, rec_owner, alice1.rec_pk,
    prev.recovery_endorsement, 3, None,
  )
  let carried_jump = make_keyset_record(
    "usr_alice", 5, alice2.enc_pk, alice2.sign_pk, alice2.sign_sk, rec_owner, alice1.rec_pk,
    prev.recovery_endorsement, 3, None,
  )
  let assert Error(v4_store.InvalidSignature) = v4_store.update_keyset(storage, e3, carried_jump)
  let assert Ok(e4) = v4_store.update_keyset(storage, e3, routine_v4)
  let assert Error(v4_store.VersionConflict(_)) = v4_store.update_keyset(storage, e4, routine_v4)

  let tuple = v4_store.encode_recovery_endorsement_body(
    "usr_alice", 5, alice2.sign_pk, alice2.enc_pk, rec_other, alice2.rec_pk,
  )
  let ctx = <<"droppass/p4-recovery-endorse/v4":utf8>>
  let assert Ok(prior) = v4_afk_auth.mldsa87_sign_domain(alice1.rec_sk, ctx, tuple)
  let assert Ok(fresh) = v4_afk_auth.mldsa87_sign_domain(alice2.rec_sk, ctx, tuple)
  let transfer = fn(self_sig, old_proof) {
    make_keyset_record(
      "usr_alice", 5, alice2.enc_pk, alice2.sign_pk, alice2.sign_sk, rec_other, alice2.rec_pk,
      self_sig, 5, old_proof,
    )
  }
  let assert Error(v4_store.InvalidSignature) = v4_store.update_keyset(storage, e4, transfer(fresh, None))
  let assert Error(v4_store.InvalidSignature) = v4_store.update_keyset(storage, e4, transfer(prior, Some(prior)))
  let assert Error(v4_store.InvalidSignature) = v4_store.update_keyset(storage, e4, transfer(fresh, Some(fresh)))
  let assert Ok(e5) = v4_store.update_keyset(storage, e4, transfer(fresh, Some(prior)))
  let post_transfer = fn(proof) {
    make_keyset_record(
      "usr_alice", 6, alice2.enc_pk, alice2.sign_pk, alice2.sign_sk, rec_other, alice2.rec_pk,
      fresh, 5, proof,
    )
  }
  let assert Error(v4_store.InvalidSignature) = v4_store.update_keyset(storage, e5, post_transfer(None))
  let assert Ok(_) = v4_store.update_keyset(storage, e5, post_transfer(Some(prior)))
  io.println("v4_keyset_endorsed_cas_enc_pk_binding_and_jump_catchup OK")
}

fn vault_cbor_cas_succession_rotation_38_members_and_limits() {
  let storage = mem_storage()
  let alice = make_actor("alice", "owner", 1)
  let bob = make_actor("bob", "admin", 2)
  let carol = make_actor("carol", "member", 3)
  let dave = make_actor("dave", "member", 4)
  let bob_evil = TestActor(..bob, enc_pk: repeat_byte(1216, 99))
  let nonce = string.repeat("1", 32)
  let vid = genesis_vid(nonce, Some("org_1"), alice)
  let m1 = build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [#("alice", 1)])
  let m1_sig = sign_manifest(alice.sign_sk, m1)

  // P1-C: deeply nested CBOR (65536 nested array tags) rejected instantly by depth cap!
  let deep = repeat_byte(65_536, 0x81)
  let assert Error(v4_store.InvalidInput("invalid_manifest_cbor")) = v4_store.decode_manifest_cbor(deep)

  // P1-G: org whitelist blocks outsider until member.enrolled arrives!
  let assert Error(v4_store.Forbidden) =
    v4_store.create_vault(storage, "alice", vid, nonce, m1, m1_sig, True)
  let assert Ok(_) =
    v4_afk_events.process_event(storage, v4_afk_events.AfkEvent(1, Some("org_1"), "member.enrolled", Some("alice"), None))

  // Reject missing current-epoch key for member (P2-F).
  let no_key_m1 = build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [])
  let assert Error(v4_store.InvalidInput("invalid_manifest_cbor")) = v4_store.decode_manifest_cbor(no_key_m1)

  // Astra P1-1: PreconditionFailed on immutable candidate object that vanished returns error (not silent Ok)!
  let vanish_storage = port.Storage(..storage, put_if_none_match: fn(path, bytes) {
    case string.contains(path, "/manifests/") {
      True -> Error(port.PreconditionFailed)
      False -> storage.put_if_none_match(path, bytes)
    }
  })
  let assert Error(v4_store.NotFound) =
    v4_store.create_vault(vanish_storage, "alice", vid, nonce, m1, m1_sig, True)

  // Normal creation succeeds; Astra P2-7 retry succeeds even AFTER rev 2!
  let assert Ok(#(h0, _)) = v4_store.create_vault(storage, "alice", vid, nonce, m1, m1_sig, True)
  let rec1 = v4_store.CommitRecord(vid, 1, "i1", "password", 1, 0, repeat_byte(12, 5), <<"ct":utf8>>)
  let c1_u = v4_store.CommitRequest(1, 1, 1, h0.manifest_hash, "alice", [rec1], <<>>)
  let c1 = v4_store.CommitRequest(..c1_u, author_signature: sign_commit(alice.sign_sk, vid, c1_u))
  // Write immutable candidates, then lose the CAS on the head. Neither
  // the candidate log nor the manifest and its marker may be observable.
  let lose_cas = port.Storage(..storage, put_if_match: fn(path, etag, bytes) {
    case path == v4_store.vault_head_path(vid) {
      True -> Error(port.PreconditionFailed)
      False -> storage.put_if_match(path, etag, bytes)
    }
  })
  let assert Error(v4_store.VersionConflict("cas_conflict")) =
    v4_store.commit_vault(lose_cas, vid, "alice", c1)
  let staged_hash = v4_afk_auth.sha256_hex(v4_store.encode_commit_log(vid, c1))
  let assert Ok(_) = storage.read_object(v4_store.vault_log_entry_path(vid, staged_hash))
  let assert Error(v4_store.NotFound) = v4_store.read_log(storage, vid, 1)
  let assert Ok(#(h1, _)) = v4_store.commit_vault(storage, vid, "alice", c1)
  let assert Error(v4_store.NotFound) = v4_store.read_log_at(storage, h0, 1)

  let m2 = build_manifest_cbor(nonce, Some("org_1"), 2, 1, "alice", [alice, bob], [#("alice", 1), #("bob", 1)])
  let assert Error(v4_store.VersionConflict("cas_conflict")) =
    v4_store.update_manifest(lose_cas, vid, "alice", 1, sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2))
  let assert Error(v4_store.NotFound) = v4_store.read_manifest(storage, vid, 2)
  let assert Error(v4_store.NotFound) = v4_store.read_log(storage, vid, 2)
  let assert Ok(#(_, _, False, [])) =
    v4_store.update_manifest(storage, vid, "alice", 1, sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2))
  // Astra P2-7: retrying genesis create_vault after rev 2 still succeeds idempotently!
  let assert Ok(#(still_h2, _)) = v4_store.create_vault(storage, "alice", vid, nonce, m1, m1_sig, True)
  let assert True = still_h2.manifest_rev == 2
  // Astra P2-6: seq 1 (commit) AND seq 2 (manifest marker) are both readable with zero gaps!
  let assert Ok(_) = v4_store.read_log(storage, vid, 1)
  let assert Ok(marker_bytes) = v4_store.read_log(storage, vid, 2)
  let assert True = string.contains(bit_array.to_string(marker_bytes) |> result.unwrap(""), "\"manifest\"")

  let assert Error(v4_store.NotFound) = v4_store.read_manifest_at(storage, h1, 2)
  let assert Error(v4_store.NotFound) = v4_store.read_log_at(storage, h1, 2)
  let assert Ok(previous_dir) = v4_store.read_vault_directory_at(storage, h1)
  let assert True = previous_dir.manifest_rev == 1
  let assert Ok(_) = v4_store.read_manifest(storage, vid, 2)
  // A path alone is insufficient. Reject a storage reply with unrelated bytes.
  let swapped = port.Storage(..storage, read_object: fn(path) {
    case path == v4_store.vault_head_path(vid) {
      True -> storage.read_object(path)
      False -> Ok(port.StoredObject(<<"unrelated":utf8>>, "etag"))
    }
  })
  let assert Error(v4_store.StorageUnavailable) = v4_store.read_log(swapped, vid, 1)
  let assert Error(v4_store.StorageUnavailable) = v4_store.read_manifest(swapped, vid, 2)

  // P2-F: changing immutable vault_nonce on manifest update is rejected!
  let bad_nonce_m3 = build_manifest_cbor(string.repeat("9", 32), Some("org_1"), 3, 1, "alice", [alice, bob, carol], [#("alice", 1), #("bob", 1), #("carol", 1)])
  let assert Error(v4_store.InvalidSignature) =
    v4_store.update_manifest(storage, vid, "alice", 2, sign_manifest(alice.sign_sk, bad_nonce_m3),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(bad_nonce_m3), bad_nonce_m3))

  // Join carol and dave.
  let m3 = build_manifest_cbor(nonce, Some("org_1"), 3, 1, "alice", [alice, bob, carol], [#("alice", 1), #("bob", 1), #("carol", 1)])
  let assert Ok(_) =
    v4_store.update_manifest(storage, vid, "alice", 2, sign_manifest(alice.sign_sk, m3),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m3), m3))
  let m4 = build_manifest_cbor(nonce, Some("org_1"), 4, 1, "alice", [alice, bob, carol, dave], [#("alice", 1), #("bob", 1), #("carol", 1), #("dave", 1)])
  let assert Ok(_) =
    v4_store.update_manifest(storage, vid, "alice", 3, sign_manifest(alice.sign_sk, m4),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m4), m4))

  // BUG-M2: admin bob CANNOT self-promote to owner while owner alice survives!
  let bob_owner = TestActor(..bob, role: "owner")
  let evil_m5 = build_manifest_cbor(nonce, Some("org_1"), 5, 2, "alice", [alice, bob_owner, carol], [#("alice", 2), #("bob", 2), #("carol", 2)])
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(storage, vid, "bob", 4, sign_manifest(bob.sign_sk, evil_m5),
      v4_store.RemoveMemberAndRekey(["dave"], Some("bob"), 2, v4_afk_auth.sha256_hex(evil_m5), evil_m5))

  // P1-D + P1-E + P2-G + P2-H: plain member carol SELF-ROTATES keys + rotates recovery_sign_pk!
  let carol2_base = make_actor("carol", "member", 44)
  let new_rec_pub = valid_x25519_pub("5")
  let rot_body = v4_store.encode_recovery_endorsement_body("carol", 2, carol2_base.sign_pk, carol2_base.enc_pk, new_rec_pub, carol2_base.rec_pk)
  let assert Ok(rot_end) = v4_afk_auth.mldsa87_sign_domain(carol.rec_sk, <<"droppass/p4-recovery-endorse/v4":utf8>>, rot_body)
  let m5_rot = build_manifest_cbor(nonce, Some("org_1"), 5, 2, "alice", [alice, bob, carol2_base, dave], [#("alice", 1), #("bob", 1), #("carol", 1), #("alice", 2), #("bob", 2), #("carol", 2), #("dave", 2)])
  let assert Ok(#(_, _, False, [])) =
    v4_store.update_manifest(storage, vid, "carol", 4, sign_manifest(carol.sign_sk, m5_rot),
      v4_store.RotateMemberKeys("carol", 2, new_rec_pub, Some(carol2_base.rec_pk), carol.rec_pk, rot_end, 2, v4_afk_auth.sha256_hex(m5_rot), m5_rot))
  // Replay of key_version=2 rejected!
  let m6_replay = build_manifest_cbor(nonce, Some("org_1"), 6, 3, "alice", [alice, bob, carol2_base, dave], [#("alice", 3), #("bob", 3), #("carol", 3), #("dave", 3)])
  let assert Error(v4_store.VersionConflict("key_version_conflict")) =
    v4_store.update_manifest(storage, vid, "carol", 5, sign_manifest(carol2_base.sign_sk, m6_replay),
      v4_store.RotateMemberKeys("carol", 2, new_rec_pub, Some(carol2_base.rec_pk), carol2_base.rec_pk, rot_end, 3, v4_afk_auth.sha256_hex(m6_replay), m6_replay))
  // Directory endpoint exposes carol's new keys, key_version=2, and rotation_proof!
  let assert Ok(dir) = v4_store.read_vault_directory(storage, vid)
  let assert True = dir.rotation_proof != None
  let assert Ok(carol_dir) = list.find(dir.members, fn(m) { m.sub == "carol" })
  let assert True = carol_dir.key_version == 2 && carol_dir.user_enc_pk == carol2_base.enc_pk

  // P0-A: batch remove [alice, bob, dave] leaving ONLY plain member carol -> emergency succession=True!
  let carol_owner = TestActor(..carol2_base, role: "owner")
  let m6_succ = build_manifest_cbor(nonce, Some("org_1"), 6, 3, "alice", [carol_owner], [#("carol", 3)])
  let assert Ok(#(h6, _, True, removed)) =
    v4_store.update_manifest(storage, vid, "carol", 5, sign_manifest(carol2_base.sign_sk, m6_succ),
      v4_store.RemoveMemberAndRekey(["alice", "bob", "dave"], Some("carol"), 3, v4_afk_auth.sha256_hex(m6_succ), m6_succ))
  let assert True = !h6.rekey_pending && list.length(removed) == 3

  // Cross-removal pin mismatch blocks bob rejoining with swapped enc_pk.
  let evil_rejoin = build_manifest_cbor(nonce, Some("org_1"), 7, 3, "alice", [carol_owner, bob_evil], [#("carol", 3), #("bob", 3)])
  let assert Error(v4_store.PinnedKeyMismatch("bob")) =
    v4_store.update_manifest(storage, vid, "carol", 6, sign_manifest(carol2_base.sign_sk, evil_rejoin),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(evil_rejoin), evil_rejoin))

  // P2-K: single-owner vault member removed & re-added via AutoJoin clears rekey_pending!
  let assert Ok(True) = v4_store.mark_member_removed_for_rekey(storage, vid, "bob") |> result.replace(True) |> fn(_) {
    let m_bob = build_manifest_cbor(nonce, Some("org_1"), 7, 3, "alice", [carol_owner, bob], [#("carol", 3), #("bob", 3)])
    let assert Ok(_) = v4_store.update_manifest(storage, vid, "carol", 6, sign_manifest(carol2_base.sign_sk, m_bob),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m_bob), m_bob))
    let assert Ok(True) = v4_store.mark_member_removed_for_rekey(storage, vid, "bob")
    let assert Ok(#(re_head, _)) = v4_store.read_head(storage, vid)
    let assert True = re_head.rekey_pending
    let m_bob_back = build_manifest_cbor(nonce, Some("org_1"), 8, 3, "alice", [carol_owner, bob], [#("carol", 3), #("bob", 3)])
    let assert Ok(#(unfrozen, _, False, [])) = v4_store.update_manifest(storage, vid, "carol", 7, sign_manifest(carol2_base.sign_sk, m_bob_back),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m_bob_back), m_bob_back))
    let assert True = !unfrozen.rekey_pending && unfrozen.pending_removals == []
    Ok(True)
  }

  // Astra P3-13: real 37 -> 38 member staged manifest update succeeds!
  let extras = list.map(int_range(1, 36), fn(i) { make_actor("usr_m_" <> int.to_string(i), "member", { i % 200 } + 10) })
  let all38 = [carol_owner, bob, ..extras]
  let keys38 = list.map(all38, fn(m) { #(m.sub, 3) })
  let m38 = build_manifest_cbor(nonce, Some("org_1"), 9, 3, "alice", all38, keys38)
  let assert Ok(staged_hash) = v4_store.stage_manifest(storage, vid, m38)
  let assert Ok(got_staged) = v4_store.read_staged_manifest(storage, vid, staged_hash)
  let assert True = got_staged == m38 && bit_array.byte_size(m38) > 100_000
  io.println("v4_vault_cbor_cas_succession_rotation_38_members_and_limits OK")
}

fn approvals_e2e_signed_grants_slots_bug_a1_and_outcome_unknown() {
  let _ = sync_events.start_local()
  let storage = mem_storage()
  let alice = make_actor("alice", "owner", 1)
  let bob = make_actor("bob", "member", 2)
  let outsider = make_actor("outsider", "member", 3)
  let nonce = string.repeat("2", 32)
  let vid = genesis_vid(nonce, Some("org_1"), alice)
  let m1 = build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [#("alice", 1)])
  let assert Ok(_) = v4_store.create_vault(storage, "alice", vid, nonce, m1, sign_manifest(alice.sign_sk, m1), False)
  let m2 = build_manifest_cbor(nonce, Some("org_1"), 2, 1, "alice", [alice, bob], [#("alice", 1), #("bob", 1)])
  let assert Ok(_) = v4_store.update_manifest(storage, vid, "alice", 1, sign_manifest(alice.sign_sk, m2),
    v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2))

  let assert Ok(#(caller_pk, caller_sk)) = v4_afk_auth.mldsa87_generate_key()
  let disk_hash = v4_afk_auth.sha256_hex(repeat_byte(1216, 77))
  let reg_body = v4_approvals.encode_caller_reg_body(vid, "bob_bot", disk_hash, caller_pk)
  let assert Ok(reg_sig) = v4_afk_auth.mldsa87_sign_domain(bob.sign_sk, <<"droppass/p4-caller-reg/v4":utf8>>, reg_body)
  let assert Ok(#(_, ctok)) =
    v4_approvals.register_caller(storage, vid, "bob_bot", disk_hash, caller_pk, reg_sig, "bob")

  let eph = repeat_byte(1216, 8)
  let env = <<"opaque-req-env":utf8>>
  let base_req =
    v4_approvals.ApprovalRecord(
      req_id: "req_r4_1", vault_id: vid, caller_id: "bob_bot", source: "monoid_chat",
      grant_kind: "once", request_envelope: v4_afk_auth.b64url_encode(env),
      created_at: 1000, ttl_secs: 600, req_eph_pk_hash: "", req_eph_pk_b64: v4_afk_auth.b64url_encode(eph),
      eph_is_memory_only: True, caller_signature: "", caller_sign_pk: "",
      registered_by: "", registration_sig: "", status: v4_approvals.Pending,
    )
  let make_signed_req = fn(req: v4_approvals.ApprovalRecord) {
    let assert Ok(req_body) = v4_approvals.encode_approval_request_sign_body(req, env, eph)
    let assert Ok(req_sig) = v4_afk_auth.mldsa87_sign_domain(caller_sk, <<"droppass/p4-approval-req/v4":utf8>>, req_body)
    v4_approvals.ApprovalRecord(..req, caller_signature: v4_afk_auth.b64url_encode(req_sig))
  }
  let signed_req = make_signed_req(base_req)

  // P1-B: poisoned millisecond created_at rejected (> ±300s clock skew)!
  let poisoned = make_signed_req(v4_approvals.ApprovalRecord(..base_req, req_id: "req_ms", created_at: 1_000_000))
  let assert Error(v4_approvals.InvalidRequest("invalid_approval_request")) =
    v4_approvals.submit_approval(storage, sync_events.Local, ctok, poisoned, 1000)

  // P0-B: submitted approval embeds caller credential fields!
  let assert Ok(saved) = v4_approvals.submit_approval(storage, sync_events.Local, ctok, signed_req, 1005)
  let assert True = saved.registered_by == "bob" && saved.caller_sign_pk != "" && saved.registration_sig != ""

  // Astra P1-5 & P2-C: expired pending blob upload rejected (410), slot released on write
  // failure, unexpired reservation kept on NotFound, and cross-vault pollution filtered out!
  let assert Error(v4_approvals.Expired) =
    v4_approvals.put_approval_blob(storage, "req_r4_1", "exp_b", <<"x":utf8>>, None, 1700)
  let other_vid = string.repeat("c", 32)
  let assert Ok(_) =
    storage.put_if_none_match(
      v4_approvals.pending_index_path(other_vid),
      json.array([json.object([#("req_id", json.string("req_r4_1")), #("expires_at", json.int(9999))])], fn(x) { x })
      |> json.to_string
      |> bit_array.from_string,
    )
  let assert Ok([]) = v4_approvals.list_pending_approvals(storage, other_vid, 1010)
  let fail_put_path = v4_approvals.approval_path("req_fail_slot")
  let fail_put = port.Storage(..storage, put_if_none_match: fn(path, bytes) {
    case path == fail_put_path {
      True -> Error(port.ConnectionFailed("boom"))
      False -> storage.put_if_none_match(path, bytes)
    }
  })
  let fail_req = make_signed_req(v4_approvals.ApprovalRecord(..base_req, req_id: "req_fail_slot"))
  let assert Error(v4_approvals.StorageFailure) =
    v4_approvals.submit_approval(fail_put, sync_events.Local, ctok, fail_req, 1005)
  let assert Ok([only_r4_1]) = v4_approvals.list_pending_approvals(storage, vid, 1010)
  let assert True = only_r4_1.req_id == "req_r4_1"
  let assert Ok(idx_obj) = storage.read_object(v4_approvals.pending_index_path(vid))
  let assert False = string.contains(bit_array.to_string(idx_obj.bytes) |> result.unwrap(""), "req_fail_slot")

  // Astra P2-9: blob_ref requires expected_blob_sha256!
  let resp = <<"sealed-resp":utf8>>
  let resp_b64 = v4_afk_auth.b64url_encode(resp)
  let rbody = v4_approvals.encode_approval_response_sign_body("req_r4_1", vid, "approved", "alice", resp)
  let assert Ok(rsig) = v4_afk_auth.mldsa87_sign_domain(alice.sign_sk, <<"droppass/p4-approval-resp/v4":utf8>>, rbody)
  let rsig_b64 = v4_afk_auth.b64url_encode(rsig)
  let assert Ok(bhash) = v4_approvals.put_approval_blob(storage, "req_r4_1", "b1", <<"enc-blob":utf8>>, None, 1010)
  let assert Error(v4_approvals.InvalidRequest("missing_blob_sha256")) =
    v4_approvals.decide_approval(storage, sync_events.Local, "req_r4_1", "approved", "alice", resp_b64, rsig_b64, Some("b1"), None, 1010)

  // Astra P2-10: OutcomeUnknown propagates when S3 write status is unknown and read-back is still pending!
  let app_path = v4_approvals.approval_path("req_r4_1")
  let unknown_store = port.Storage(..storage, put_if_match: fn(path, etag, bytes) {
    case path == app_path {
      True -> Error(port.OutcomeUnknown("timeout"))
      False -> storage.put_if_match(path, etag, bytes)
    }
  })
  let assert Error(v4_approvals.OutcomeUnknown) =
    v4_approvals.decide_approval(unknown_store, sync_events.Local, "req_r4_1", "approved", "alice", resp_b64, rsig_b64, Some("b1"), Some(bhash), 1010)

  // Valid approve succeeds.
  let assert Ok(_) =
    v4_approvals.decide_approval(storage, sync_events.Local, "req_r4_1", "approved", "alice", resp_b64, rsig_b64, Some("b1"), Some(bhash), 1010)
  // P2-B: non-member probing already-decided request gets NotFound (404), NOT AlreadyDecided!
  let assert Error(v4_approvals.NotFound) =
    v4_approvals.decide_approval(storage, sync_events.Local, "req_r4_1", "denied", outsider.sub, resp_b64, rsig_b64, None, None, 1011)
  // Member gets AlreadyDecided.
  let assert Error(v4_approvals.AlreadyDecided(_)) =
    v4_approvals.decide_approval(storage, sync_events.Local, "req_r4_1", "denied", "bob", resp_b64, rsig_b64, None, None, 1011)

  // Astra P2-11 + BUG-A1: active standing grant allows submit, idempotent retry re-indexes without un-revoking,
  // and revoking grant blocks BOTH new submit AND approving an already-in-flight request!
  let gbody = v4_approvals.encode_plugin_grant_body("g1", vid, "slack_bot", "read:tok", "alice")
  let assert Ok(gsig) = v4_afk_auth.mldsa87_sign_domain(alice.sign_sk, <<"droppass/p4-plugin-grant/v4":utf8>>, gbody)
  let grant = v4_approvals.PluginGrant("g1", vid, "slack_bot", "read:tok", "alice", gsig, False, 1000)
  let assert Ok(_) = v4_approvals.create_plugin_grant(storage, grant)
  let stand_req = make_signed_req(v4_approvals.ApprovalRecord(..base_req, req_id: "req_stand_ok", grant_kind: "plugin_standing:slack_bot:read:tok"))
  let assert Ok(_) = v4_approvals.submit_approval(storage, sync_events.Local, ctok, stand_req, 1005)
  let assert Ok(_) = v4_approvals.revoke_plugin_grant(storage, vid, "g1")
  let assert Ok(still_revoked) = v4_approvals.create_plugin_grant(storage, grant)
  let assert True = still_revoked.revoked
  let sr_body = v4_approvals.encode_approval_response_sign_body("req_stand_ok", vid, "approved", "alice", resp)
  let assert Ok(sr_sig) = v4_afk_auth.mldsa87_sign_domain(alice.sign_sk, <<"droppass/p4-approval-resp/v4":utf8>>, sr_body)
  let assert Error(v4_approvals.CallerUnauthorized) =
    v4_approvals.decide_approval(storage, sync_events.Local, "req_stand_ok", "approved", "alice", resp_b64, v4_afk_auth.b64url_encode(sr_sig), None, None, 1010)
  // Cancelling the in-flight request still succeeds!
  let cr_body = v4_approvals.encode_approval_response_sign_body("req_stand_ok", vid, "cancelled", "alice", resp)
  let assert Ok(cr_sig) = v4_afk_auth.mldsa87_sign_domain(alice.sign_sk, <<"droppass/p4-approval-resp/v4":utf8>>, cr_body)
  let assert Ok(_) =
    v4_approvals.decide_approval(storage, sync_events.Local, "req_stand_ok", "cancelled", "alice", resp_b64, v4_afk_auth.b64url_encode(cr_sig), None, None, 1011)

  // BUG-A1: revoking caller also blocks approving an in-flight regular request!
  let inflight = make_signed_req(v4_approvals.ApprovalRecord(..base_req, req_id: "req_inflight"))
  let assert Ok(_) = v4_approvals.submit_approval(storage, sync_events.Local, ctok, inflight, 1005)
  let assert Ok(_) = v4_approvals.revoke_caller(storage, vid, "bob_bot")
  let ir_body = v4_approvals.encode_approval_response_sign_body("req_inflight", vid, "approved", "alice", resp)
  let assert Ok(ir_sig) = v4_afk_auth.mldsa87_sign_domain(alice.sign_sk, <<"droppass/p4-approval-resp/v4":utf8>>, ir_body)
  let assert Error(v4_approvals.CallerUnauthorized) =
    v4_approvals.decide_approval(storage, sync_events.Local, "req_inflight", "approved", "alice", resp_b64, v4_afk_auth.b64url_encode(ir_sig), None, None, 1012)
  io.println("v4_approvals_e2e_signed_grants_slots_bug_a1_and_outcome_unknown OK")
}

fn afk_events_sse_chunk_buffer_cursor_and_retry_queue() {
  let p0 = v4_afk_events.new_sse_parser()
  let assert Ok(#([], p1)) = v4_afk_events.feed_sse(p0, "data: {\"seq\":7,\"org_id\":\"org_1\",")
  let assert Ok(#([], p2)) = v4_afk_events.feed_sse(p1, "\"event_type\":\"member.updated\",")
  let assert Ok(#([evt], _)) = v4_afk_events.feed_sse(p2, "\"payload_json\":{\"sub\":\"usr_x\"}}\n\n")
  let assert True = evt.seq == 7 && evt.event_type == "member.updated" && evt.sub == Some("usr_x")
  let assert Error("invalid_event_json") = v4_afk_events.parse_sse_events("data: {bad-json\n\n")

  // P2-D: broken vault head queued into retry_vaults without stalling global SSE cursor!
  let storage = mem_storage()
  let bad_vid = string.repeat("b", 32)
  let assert Ok(_) = storage.put_if_none_match(v4_store.org_vaults_path("org_1"), json.array([bad_vid], json.string) |> json.to_string |> bit_array.from_string)
  let bad_head_path = v4_store.vault_head_path(bad_vid)
  let flaky = port.Storage(..storage, read_object: fn(path) {
    case path == bad_head_path {
      True -> Error(port.ConnectionFailed("corrupt"))
      False -> storage.read_object(path)
    }
  })
  let assert Ok(v4_afk_events.Processed(0, 0, [])) =
    v4_afk_events.process_event_at(flaky, v4_afk_events.AfkEvent(1, Some("org_1"), "member.removed", Some("usr_x"), None), 1000)
  let assert Ok(#(1, _)) = v4_afk_events.read_cursor(storage)
  let assert Ok([entry]) = v4_afk_events.read_retry_vaults(storage)
  let assert True = entry == bad_vid <> ":usr_x"
  io.println("v4_afk_events_sse_chunk_buffer_cursor_and_retry_queue OK")
}
