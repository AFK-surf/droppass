import droppass/sync_events
import droppass/v4_afk_auth
import droppass/v4_afk_events
import droppass/v4_approvals
import droppass/v4_events_dialer
import droppass/v4_http
import droppass/v4_store
import gleam/bit_array
import gleam/dict
import gleam/erlang/process
import gleam/http
import gleam/http/response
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
  paged_indexes_3000_items_sharding_and_cbor_dos()
  empty_vault_reentry_after_all_departed()
  approvals_e2e_signed_grants_slots_bug_a1_and_outcome_unknown()
  afk_events_sse_chunk_buffer_cursor_and_retry_queue()
  round2_shard_overflow_and_head_completeness()
  round2_monotonic_org_events_retries_and_races()
  round3_intent_isolation_unknown_and_edge_hardening()
  pre_enablement_hardening_regressions()
  r2_hardening_regressions()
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
          build_bytes(rem - 64, byte, <<
            acc:bits,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
            byte:8,
          >>)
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
    key_version: Int,
  )
}

fn make_actor(sub: String, role: String, enc_seed: Int) -> TestActor {
  let assert Ok(#(sign_pk, sign_sk)) = v4_afk_auth.mldsa87_generate_key()
  let assert Ok(#(rec_pk, rec_sk)) = v4_afk_auth.mldsa87_generate_key()
  TestActor(
    sub:,
    role:,
    enc_pk: repeat_byte(1216, enc_seed),
    sign_pk:,
    sign_sk:,
    rec_pk:,
    rec_sk:,
    key_version: 1,
  )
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
        cbor_head(4, 8),
        cbor_text(m.sub),
        cbor_text(m.role),
        cbor_bytes(m.enc_pk),
        cbor_bytes(m.sign_pk),
        cbor_text(v4_afk_auth.sha256_hex(m.enc_pk)),
        cbor_text(v4_afk_auth.sha256_hex(m.sign_pk)),
        cbor_text(v4_afk_auth.sha256_hex(m.rec_pk)),
        cbor_head(0, m.key_version),
      ])
    })
  let keys_cbor =
    list.fold(
      epoch_key_entries,
      cbor_head(4, list.length(epoch_key_entries)),
      fn(acc, row) {
        bit_array.concat([
          acc,
          cbor_head(4, 3),
          cbor_text(row.0),
          cbor_head(0, row.1),
          hybrid_box_cbor(row.1 + 5),
        ])
      },
    )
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

fn genesis_vid(
  nonce: String,
  org_id: Option(String),
  creator: TestActor,
) -> String {
  let stripped =
    build_manifest_cbor(nonce, org_id, 1, 1, creator.sub, [creator], [])
  string.slice(v4_afk_auth.sha256_hex(stripped), 0, 32)
}

fn sign_manifest(sk: BitArray, mcbor: BitArray) -> BitArray {
  let assert Ok(sig) =
    v4_afk_auth.mldsa87_sign_domain(
      sk,
      <<"droppass/p4-manifest/v4":utf8>>,
      mcbor,
    )
  sig
}

fn sign_commit(
  sk: BitArray,
  vault_id: String,
  req: v4_store.CommitRequest,
) -> BitArray {
  let assert Ok(sig) =
    v4_afk_auth.mldsa87_sign_domain(
      sk,
      <<"droppass/p4-commit/v4":utf8>>,
      v4_store.encode_commit_cbor(vault_id, req),
    )
  sig
}

fn sign_jwt(hdr_json: String, pay_json: String, sk: BitArray) -> String {
  let hdr_b64 = v4_afk_auth.b64url_encode(bit_array.from_string(hdr_json))
  let pay_b64 = v4_afk_auth.b64url_encode(bit_array.from_string(pay_json))
  let input = hdr_b64 <> "." <> pay_b64
  let assert Ok(sig) =
    v4_afk_auth.mldsa87_sign(sk, bit_array.from_string(input))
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
      let body =
        v4_store.encode_recovery_endorsement_body(
          sub,
          kv,
          sign_pk,
          enc_pk,
          rec_pub,
          rec_pk,
        )
      let assert Ok(s) =
        v4_afk_auth.mldsa87_sign_domain(
          rsk,
          <<"droppass/p4-recovery-endorse/v4":utf8>>,
          body,
        )
      s
    }
  }
  make_keyset_record(
    sub,
    kv,
    enc_pk,
    sign_pk,
    sign_sk,
    rec_pub,
    rec_pk,
    endorsement,
    kv,
    None,
  )
}

fn make_keyset_record(
  sub: String,
  kv: Int,
  enc_pk: BitArray,
  sign_pk: BitArray,
  sign_sk: BitArray,
  rec_pub: String,
  rec_pk: BitArray,
  endorsement: BitArray,
  at_version: Int,
  transfer: Option(BitArray),
) -> v4_store.KeysetRecord {
  let #(arity, trailer) = case transfer {
    Some(proof) -> #(
      6,
      bit_array.concat([cbor_head(0, at_version), cbor_bytes(proof)]),
    )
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
  let assert Ok(sig) =
    v4_afk_auth.mldsa87_sign_domain(
      sign_sk,
      <<"droppass/p4-keyset/v4":utf8>>,
      body,
    )
  v4_store.KeysetRecord(
    sub:,
    key_version: kv,
    user_sign_pk: sign_pk,
    recovery_pub: rec_pub,
    body_cbor: body,
    signature: sig,
    device_public_keys: dict.from_list([
      #("dev_a", v4_afk_auth.b64url_encode(enc_pk)),
    ]),
  )
}

fn afk_id_jwt_sessions_and_sidless_revoked_before() {
  let storage = mem_storage()
  let assert Ok(#(pk, sk)) = v4_afk_auth.mldsa87_generate_key()
  let jwks_json =
    "{\"keys\":[{\"kty\":\"EC\",\"alg\":\"ES256\",\"kid\":\"old\"},{\"kty\":\"AKP\",\"alg\":\"ML-DSA-87\",\"kid\":\"k1\",\"pub\":\""
    <> v4_afk_auth.b64url_encode(pk)
    <> "\"}]}"
  let assert Ok(jwks) = v4_afk_auth.parse_jwks(jwks_json)
  let cfg =
    v4_afk_auth.AuthConfig(
      "https://auth.afk.surf",
      "https://sync.droppass.ai",
      jwks,
    )

  // Valid signatures must not bypass strict JSON or header policy.
  let header = "{\"alg\":\"ML-DSA-87\",\"typ\":\"JWT\",\"kid\":\"k1\"}"
  let claims =
    "{\"iss\":\""
    <> cfg.issuer
    <> "\",\"aud\":\""
    <> cfg.audience
    <> "\",\"sub\":\"usr_a\",\"jti\":\"j1\",\"iat\":1000,\"exp\":1300}"
  let assert Ok(_) =
    v4_afk_auth.verify_afk_token(cfg, sign_jwt(header, claims, sk), 1005)
  list.each(
    [
      #(string.replace(header, "{", "{\"kid\":\"k1\","), claims),
      #(header, string.replace(claims, "{", "{\"exp\":1300,")),
      #(string.replace(header, "{", "{\"crit\":[],"), claims),
      #(string.replace(header, "JWT", "other"), claims),
    ],
    fn(pair) {
      let assert Error(v4_afk_auth.InvalidToken) =
        v4_afk_auth.verify_afk_token(cfg, sign_jwt(pair.0, pair.1, sk), 1005)
      Nil
    },
  )

  // Future nbf rejected.
  let future_nbf =
    sign_jwt(
      "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
      "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_bob\",\"sid\":\"ses_f\",\"jti\":\"j_nbf\",\"iat\":1000,\"nbf\":1200,\"exp\":1300}",
      sk,
    )
  let assert Error(v4_afk_auth.InvalidToken) =
    v4_afk_auth.verify_afk_token(cfg, future_nbf, 1005)

  // P1-F: sid-less narrow token issued before session.revoked is revoked & blocked from exchange,
  // while a fresh token issued after the cutoff succeeds.
  let old_sidless =
    sign_jwt(
      "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
      "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_carol\",\"jti\":\"j_sl_1\",\"iat\":1000,\"exp\":2000}",
      sk,
    )
  let assert Ok(#(sl_bearer, _)) =
    v4_afk_auth.exchange_afk_token(storage, cfg, old_sidless, "dev_1", 1005)
  let assert Ok(_) =
    v4_afk_events.process_event_at(
      storage,
      v4_afk_events.AfkEvent(
        1,
        None,
        "session.revoked",
        Some("usr_carol"),
        Some("unknown_sid"),
        None,
      ),
      1050,
    )
  let assert Error(v4_afk_auth.RevokedSession) =
    v4_afk_auth.verify_session_bearer_at(storage, sl_bearer, 1055)
  let old_sidless_2 =
    sign_jwt(
      "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
      "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_carol\",\"jti\":\"j_sl_2\",\"iat\":1040,\"exp\":2000}",
      sk,
    )
  let assert Error(v4_afk_auth.RevokedSession) =
    v4_afk_auth.exchange_afk_token(storage, cfg, old_sidless_2, "dev_2", 1055)
  let fresh_sidless =
    sign_jwt(
      "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
      "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_carol\",\"jti\":\"j_sl_3\",\"iat\":1060,\"exp\":2000}",
      sk,
    )
  let assert Ok(_) =
    v4_afk_auth.exchange_afk_token(storage, cfg, fresh_sidless, "dev_3", 1065)

  // Storage failure on session read surfaces StorageFailure instead of InvalidToken.
  let broken_store =
    port.Storage(..storage, read_object: fn(_) {
      Error(port.ConnectionFailed("down"))
    })
  let assert Error(v4_afk_auth.StorageFailure(_)) =
    v4_afk_auth.verify_session_bearer_at(broken_store, sl_bearer, 1055)

  // Logout BEFORE exchange blocks later exchange with exact sid.
  let race_tok =
    sign_jwt(
      "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
      "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_bob\",\"sid\":\"ses_race\",\"jti\":\"j_race\",\"iat\":1000,\"exp\":1300}",
      sk,
    )
  let assert Ok(_) =
    v4_afk_events.process_event_at(
      storage,
      v4_afk_events.AfkEvent(
        2,
        None,
        "session.revoked",
        Some("usr_bob"),
        Some("ses_race"),
        None,
      ),
      1001,
    )
  let assert Error(v4_afk_auth.RevokedSession) =
    v4_afk_auth.exchange_afk_token(storage, cfg, race_tok, "dev_1", 1005)

  // Valid exchange + jti replay rejected + session list/expiry/revoke.
  let ok_tok =
    sign_jwt(
      "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
      "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_bob\",\"sid\":\"ses_ok\",\"jti\":\"j_ok\",\"iat\":1000,\"exp\":1300}",
      sk,
    )
  let assert Ok(#(bearer, session)) =
    v4_afk_auth.exchange_afk_token(storage, cfg, ok_tok, "dev_1", 1005)
  let assert Error(v4_afk_auth.InvalidToken) =
    v4_afk_auth.exchange_afk_token(storage, cfg, ok_tok, "dev_1", 1005)
  let assert Ok(_) = v4_afk_auth.verify_session_bearer_at(storage, bearer, 1010)
  let assert Error(v4_afk_auth.ExpiredSession) =
    v4_afk_auth.verify_session_bearer_at(
      storage,
      bearer,
      1005 + v4_afk_auth.max_session_ttl_seconds,
    )
  let assert Ok([listed]) =
    v4_afk_auth.list_active_sessions(storage, "usr_bob", 1010)
  let assert True = listed.token_hash == session.token_hash
  let assert Ok(False) =
    v4_afk_auth.revoke_own_session(storage, "usr_mallory", session.token_hash)
  let assert Ok(True) =
    v4_afk_auth.revoke_own_session(storage, "usr_bob", session.token_hash)
  let assert Error(v4_afk_auth.RevokedSession) =
    v4_afk_auth.verify_session_bearer_at(storage, bearer, 1010)
  io.println("v4_afk_id_jwt_sessions_and_sidless_revoked_before OK")
}

fn keyset_endorsed_cas_enc_pk_binding_and_jump_catchup() {
  // Same deterministic CBOR vector as keyset_transition_test.pion.
  let assert <<
    0x87,
    4,
    0x61,
    0x73,
    0x18,
    0x18,
    0x41,
    0x61,
    0x41,
    0x62,
    0x61,
    0x72,
    0x41,
    0x63,
  >> =
    v4_store.encode_recovery_endorsement_body(
      "s",
      24,
      <<"a":utf8>>,
      <<"b":utf8>>,
      "r",
      <<"c":utf8>>,
    )
  let storage = mem_storage()
  let alice1 = make_actor("usr_alice", "owner", 11)
  let alice2 = make_actor("usr_alice", "owner", 22)
  let thief = make_actor("usr_alice", "owner", 33)
  let rec_owner = valid_x25519_pub("1")
  let rec_other = valid_x25519_pub("2")
  let rec_thief = valid_x25519_pub("3")

  // Invalid recovery_pub rejected.
  let assert False = v4_store.valid_recovery_pub("x25519:not-hex")
  let assert False =
    v4_store.valid_recovery_pub("x25519:" <> string.repeat("f", 64))
  let assert True = v4_store.valid_recovery_pub(rec_owner)

  let no_end =
    make_endorsed_keyset(
      "usr_alice",
      1,
      alice1.enc_pk,
      alice1.sign_pk,
      alice1.sign_sk,
      rec_owner,
      alice1.rec_pk,
      None,
    )
  let assert Error(v4_store.InvalidSignature) =
    v4_store.create_keyset(storage, no_end)
  let v1 =
    make_endorsed_keyset(
      "usr_alice",
      1,
      alice1.enc_pk,
      alice1.sign_pk,
      alice1.sign_sk,
      rec_owner,
      alice1.rec_pk,
      Some(alice1.rec_sk),
    )
  let assert Error(v4_store.InvalidSignature) =
    v4_store.create_keyset(
      storage,
      v4_store.KeysetRecord(..v1, recovery_pub: rec_thief),
    )
  let bad =
    v4_store.KeysetRecord(
      ..v1,
      device_public_keys: dict.from_list([
        #("dev_a", v4_afk_auth.b64url_encode(repeat_byte(1216, 88))),
      ]),
    )
  let assert Error(v4_store.InvalidInput("invalid_device_public_key")) =
    v4_store.create_keyset(storage, bad)
  let assert Ok(e1) = v4_store.create_keyset(storage, v1)
  let assert Ok(saved) = v4_store.read_keyset_version(storage, "usr_alice", 1)
  let assert True = saved.device_public_keys == v1.device_public_keys

  // Dual concurrent first activation returns winner.
  let v1_dup =
    make_endorsed_keyset(
      "usr_alice",
      1,
      alice2.enc_pk,
      alice2.sign_pk,
      alice2.sign_sk,
      rec_other,
      alice2.rec_pk,
      Some(alice2.rec_sk),
    )
  let assert Error(v4_store.KeysetExists(winner)) =
    v4_store.create_keyset(storage, v1_dup)
  let assert True = winner.recovery_pub == rec_owner

  // P2-G: endorsement binds user_enc_pk (changing enc_pk without valid endorsement fails!).
  let assert False =
    v4_store.verify_recovery_endorsement(
      "usr_alice",
      2,
      alice2.sign_pk,
      thief.enc_pk,
      rec_owner,
      alice1.rec_pk,
      {
        let body =
          v4_store.encode_recovery_endorsement_body(
            "usr_alice",
            2,
            alice2.sign_pk,
            alice2.enc_pk,
            rec_owner,
            alice1.rec_pk,
          )
        let assert Ok(s) =
          v4_afk_auth.mldsa87_sign_domain(
            alice1.rec_sk,
            <<"droppass/p4-recovery-endorse/v4":utf8>>,
            body,
          )
        s
      },
      alice1.rec_pk,
    )

  // P2-J: endorsed jump v1 -> v3 succeeds; unendorsed jump v3 -> v5 fails; lost device rejected.
  let v3_jump =
    make_endorsed_keyset(
      "usr_alice",
      3,
      alice2.enc_pk,
      alice2.sign_pk,
      alice2.sign_sk,
      rec_owner,
      alice1.rec_pk,
      Some(alice1.rec_sk),
    )
  let assert Ok(e3) = v4_store.update_keyset(storage, e1, v3_jump)
  let unendorsed_jump =
    make_endorsed_keyset(
      "usr_alice",
      5,
      alice2.enc_pk,
      alice2.sign_pk,
      alice2.sign_sk,
      rec_owner,
      alice1.rec_pk,
      None,
    )
  let assert Error(v4_store.InvalidSignature) =
    v4_store.update_keyset(storage, e3, unendorsed_jump)
  let lost_v4 =
    make_endorsed_keyset(
      "usr_alice",
      4,
      thief.enc_pk,
      alice1.sign_pk,
      alice1.sign_sk,
      rec_thief,
      thief.rec_pk,
      None,
    )
  let assert Error(v4_store.InvalidSignature) =
    v4_store.update_keyset(storage, e3, lost_v4)
  let assert Ok(prev) = v4_store.decode_keyset_body(v3_jump.body_cbor)
  let routine_v4 =
    make_keyset_record(
      "usr_alice",
      4,
      alice2.enc_pk,
      alice2.sign_pk,
      alice2.sign_sk,
      rec_owner,
      alice1.rec_pk,
      prev.recovery_endorsement,
      3,
      None,
    )
  let carried_jump =
    make_keyset_record(
      "usr_alice",
      5,
      alice2.enc_pk,
      alice2.sign_pk,
      alice2.sign_sk,
      rec_owner,
      alice1.rec_pk,
      prev.recovery_endorsement,
      3,
      None,
    )
  let assert Error(v4_store.InvalidSignature) =
    v4_store.update_keyset(storage, e3, carried_jump)
  let assert Ok(e4) = v4_store.update_keyset(storage, e3, routine_v4)
  let assert Error(v4_store.VersionConflict(_)) =
    v4_store.update_keyset(storage, e4, routine_v4)

  let tuple =
    v4_store.encode_recovery_endorsement_body(
      "usr_alice",
      5,
      alice2.sign_pk,
      alice2.enc_pk,
      rec_other,
      alice2.rec_pk,
    )
  let ctx = <<"droppass/p4-recovery-endorse/v4":utf8>>
  let assert Ok(prior) =
    v4_afk_auth.mldsa87_sign_domain(alice1.rec_sk, ctx, tuple)
  let assert Ok(fresh) =
    v4_afk_auth.mldsa87_sign_domain(alice2.rec_sk, ctx, tuple)
  let transfer = fn(self_sig, old_proof) {
    make_keyset_record(
      "usr_alice",
      5,
      alice2.enc_pk,
      alice2.sign_pk,
      alice2.sign_sk,
      rec_other,
      alice2.rec_pk,
      self_sig,
      5,
      old_proof,
    )
  }
  let assert Error(v4_store.InvalidSignature) =
    v4_store.update_keyset(storage, e4, transfer(fresh, None))
  let assert Error(v4_store.InvalidSignature) =
    v4_store.update_keyset(storage, e4, transfer(prior, Some(prior)))
  let assert Error(v4_store.InvalidSignature) =
    v4_store.update_keyset(storage, e4, transfer(fresh, Some(fresh)))
  let assert Ok(e5) =
    v4_store.update_keyset(storage, e4, transfer(fresh, Some(prior)))
  let post_transfer = fn(proof) {
    make_keyset_record(
      "usr_alice",
      6,
      alice2.enc_pk,
      alice2.sign_pk,
      alice2.sign_sk,
      rec_other,
      alice2.rec_pk,
      fresh,
      5,
      proof,
    )
  }
  let assert Error(v4_store.InvalidSignature) =
    v4_store.update_keyset(storage, e5, post_transfer(None))
  let assert Ok(_) =
    v4_store.update_keyset(storage, e5, post_transfer(Some(prior)))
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
  let personal =
    build_manifest_cbor(nonce, None, 1, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let assert Error(v4_store.InvalidInput("invalid_personal_vault_members")) =
    v4_store.create_vault(
      storage,
      "alice",
      genesis_vid(nonce, None, alice),
      nonce,
      personal,
      sign_manifest(alice.sign_sk, personal),
      True,
    )
  let assert Error(port.NotFound) =
    storage.read_object(
      "v4/accounts/" <> v4_afk_auth.sub_key_hash("bob") <> "/vaults.json",
    )
  let vid = genesis_vid(nonce, Some("org_1"), alice)
  let m1 =
    build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let m1_sig = sign_manifest(alice.sign_sk, m1)

  // P1-C: deeply nested CBOR (65536 nested array tags) rejected instantly by depth cap!
  let deep = repeat_byte(65_536, 0x81)
  let assert Error(v4_store.InvalidInput("invalid_manifest_cbor")) =
    v4_store.decode_manifest_cbor(deep)

  // P1-G: org whitelist blocks outsider until member.enrolled arrives!
  let assert Error(v4_store.Forbidden) =
    v4_store.create_vault(storage, "alice", vid, nonce, m1, m1_sig, True)
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.enrolled",
        Some("bob"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        3,
        Some("org_1"),
        "member.enrolled",
        Some("carol"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        4,
        Some("org_1"),
        "member.enrolled",
        Some("dave"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        5,
        Some("org_1"),
        "member.enrolled",
        Some("eve_inv"),
        None,
        Some("invited"),
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        6,
        Some("org_2"),
        "member.enrolled",
        Some("frank_o2"),
        None,
        Some("active"),
      ),
    )

  // Reject missing current-epoch key for member (P2-F).
  let no_key_m1 =
    build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [])
  let assert Error(v4_store.InvalidInput("invalid_manifest_cbor")) =
    v4_store.decode_manifest_cbor(no_key_m1)

  // PreconditionFailed on immutable candidate object that vanished returns error (not silent Ok)!
  let vanish_storage =
    port.Storage(..storage, put_if_none_match: fn(path, bytes) {
      case string.contains(path, "/manifests/") {
        True -> Error(port.PreconditionFailed)
        False -> storage.put_if_none_match(path, bytes)
      }
    })
  let assert Error(v4_store.NotFound) =
    v4_store.create_vault(vanish_storage, "alice", vid, nonce, m1, m1_sig, True)

  // Normal creation succeeds; genesis retry succeeds even AFTER rev 2!
  let assert Ok(#(h0, _)) =
    v4_store.create_vault(storage, "alice", vid, nonce, m1, m1_sig, True)
  let rec1 =
    v4_store.CommitRecord(vid, 1, "i1", "password", 1, 0, repeat_byte(12, 5), <<
      "ct":utf8,
    >>)
  let c1_u =
    v4_store.CommitRequest(1, 1, 1, h0.manifest_hash, "alice", [rec1], <<>>)
  let c1 =
    v4_store.CommitRequest(
      ..c1_u,
      author_signature: sign_commit(alice.sign_sk, vid, c1_u),
    )
  // Write immutable candidates, then lose the CAS on the head. Neither
  // the candidate log nor the manifest and its marker may be observable.
  let lose_cas =
    port.Storage(..storage, put_if_match: fn(path, etag, bytes) {
      case path == v4_store.vault_head_path(vid) {
        True -> Error(port.PreconditionFailed)
        False -> storage.put_if_match(path, etag, bytes)
      }
    })
  let assert Error(v4_store.VersionConflict("cas_conflict")) =
    v4_store.commit_vault(lose_cas, vid, "alice", c1)
  let staged_hash = v4_afk_auth.sha256_hex(v4_store.encode_commit_log(vid, c1))
  let assert Ok(_) =
    storage.read_object(v4_store.vault_log_entry_path(vid, staged_hash))
  let assert Error(v4_store.NotFound) = v4_store.read_log(storage, vid, 1)
  let assert Ok(#(h1, _)) = v4_store.commit_vault(storage, vid, "alice", c1)
  let assert Error(v4_store.NotFound) = v4_store.read_log_at(storage, h0, 1)

  let m2 =
    build_manifest_cbor(nonce, Some("org_1"), 2, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let assert Error(v4_store.VersionConflict("cas_conflict")) =
    v4_store.update_manifest(
      lose_cas,
      vid,
      "alice",
      1,
      sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2, None),
    )
  let assert Error(v4_store.NotFound) = v4_store.read_manifest(storage, vid, 2)
  let assert Error(v4_store.NotFound) = v4_store.read_log(storage, vid, 2)
  let assert Ok(#(_, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      1,
      sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2, None),
    )
  // Retrying genesis create_vault after rev 2 still succeeds idempotently!
  let assert Ok(#(still_h2, _)) =
    v4_store.create_vault(storage, "alice", vid, nonce, m1, m1_sig, True)
  let assert True = still_h2.manifest_rev == 2
  // seq 1 (commit) AND seq 2 (manifest marker) are both readable with zero gaps!
  let assert Ok(_) = v4_store.read_log(storage, vid, 1)
  let assert Ok(marker_bytes) = v4_store.read_log(storage, vid, 2)
  let assert True =
    string.contains(
      bit_array.to_string(marker_bytes) |> result.unwrap(""),
      "\"manifest\"",
    )

  let assert Error(v4_store.NotFound) =
    v4_store.read_manifest_at(storage, h1, 2)
  let assert Error(v4_store.NotFound) = v4_store.read_log_at(storage, h1, 2)
  let assert Ok(previous_dir) = v4_store.read_vault_directory_at(storage, h1)
  let assert True = previous_dir.manifest_rev == 1
  let assert Ok(_) = v4_store.read_manifest(storage, vid, 2)
  // A path alone is insufficient. Reject a storage reply with unrelated bytes.
  let swapped =
    port.Storage(..storage, read_object: fn(path) {
      case path == v4_store.vault_head_path(vid) {
        True -> storage.read_object(path)
        False -> Ok(port.StoredObject(<<"unrelated":utf8>>, "etag"))
      }
    })
  let assert Error(v4_store.StorageUnavailable) =
    v4_store.read_log(swapped, vid, 1)
  let assert Error(v4_store.StorageUnavailable) =
    v4_store.read_manifest(swapped, vid, 2)

  // P2-F: changing immutable vault_nonce on manifest update is rejected!
  let bad_nonce_m3 =
    build_manifest_cbor(
      string.repeat("9", 32),
      Some("org_1"),
      3,
      1,
      "alice",
      [alice, bob, carol],
      [#("alice", 1), #("bob", 1), #("carol", 1)],
    )
  let assert Error(v4_store.InvalidSignature) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      2,
      sign_manifest(alice.sign_sk, bad_nonce_m3),
      v4_store.AutoJoin(
        v4_afk_auth.sha256_hex(bad_nonce_m3),
        bad_nonce_m3,
        None,
      ),
    )

  // Join carol and dave.
  let m3 =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      3,
      1,
      "alice",
      [alice, bob, carol],
      [#("alice", 1), #("bob", 1), #("carol", 1)],
    )
  let assert Ok(_) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      2,
      sign_manifest(alice.sign_sk, m3),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m3), m3, None),
    )
  let m4 =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      4,
      1,
      "alice",
      [alice, bob, carol, dave],
      [#("alice", 1), #("bob", 1), #("carol", 1), #("dave", 1)],
    )
  let assert Ok(_) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      3,
      sign_manifest(alice.sign_sk, m4),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m4), m4, None),
    )

  // BUG-M2: admin bob CANNOT self-promote to owner while owner alice survives!
  let bob_owner = TestActor(..bob, role: "owner")
  let evil_m5 =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      5,
      2,
      "alice",
      [alice, bob_owner, carol],
      [
        #("alice", 1),
        #("bob", 1),
        #("carol", 1),
        #("alice", 2),
        #("bob", 2),
        #("carol", 2),
      ],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "bob",
      4,
      sign_manifest(bob.sign_sk, evil_m5),
      v4_store.RemoveMemberAndRekey(
        ["dave"],
        Some("bob"),
        2,
        v4_afk_auth.sha256_hex(evil_m5),
        evil_m5,
      ),
    )

  // Plain member carol self-rotates keys + recovery_sign_pk while preserving non-target historical keys (including dave).
  let carol2_base =
    TestActor(..make_actor("carol", "member", 44), key_version: 2)
  let new_rec_pub = valid_x25519_pub("5")
  let rot_body =
    v4_store.encode_recovery_endorsement_body(
      "carol",
      2,
      carol2_base.sign_pk,
      carol2_base.enc_pk,
      new_rec_pub,
      carol2_base.rec_pk,
    )
  let assert Ok(rot_end) =
    v4_afk_auth.mldsa87_sign_domain(
      carol.rec_sk,
      <<"droppass/p4-recovery-endorse/v4":utf8>>,
      rot_body,
    )
  let m5_rot =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      5,
      2,
      "alice",
      [alice, bob, carol2_base, dave],
      [
        #("alice", 1),
        #("bob", 1),
        #("carol", 1),
        #("dave", 1),
        #("alice", 2),
        #("bob", 2),
        #("carol", 2),
        #("dave", 2),
      ],
    )
  let assert Ok(#(_, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      4,
      sign_manifest(carol.sign_sk, m5_rot),
      v4_store.RotateMemberKeys(
        "carol",
        2,
        new_rec_pub,
        Some(carol2_base.rec_pk),
        carol.rec_pk,
        rot_end,
        2,
        v4_afk_auth.sha256_hex(m5_rot),
        m5_rot,
      ),
    )
  // Replay of key_version=2 rejected!
  let m6_replay =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      6,
      3,
      "alice",
      [alice, bob, carol2_base, dave],
      [
        #("alice", 1),
        #("bob", 1),
        #("carol", 1),
        #("dave", 1),
        #("alice", 3),
        #("bob", 3),
        #("carol", 3),
        #("dave", 3),
      ],
    )
  let assert Error(v4_store.VersionConflict("key_version_conflict")) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      5,
      sign_manifest(carol2_base.sign_sk, m6_replay),
      v4_store.RotateMemberKeys(
        "carol",
        2,
        new_rec_pub,
        Some(carol2_base.rec_pk),
        carol2_base.rec_pk,
        rot_end,
        3,
        v4_afk_auth.sha256_hex(m6_replay),
        m6_replay,
      ),
    )
  // Directory endpoint exposes carol's new keys, key_version=2, and rotation_proof!
  let assert Ok(dir) = v4_store.read_vault_directory(storage, vid)
  let assert True = dir.rotation_proof != None
  let assert Ok(carol_dir) = list.find(dir.members, fn(m) { m.sub == "carol" })
  let assert True =
    carol_dir.key_version == 2 && carol_dir.user_enc_pk == carol2_base.enc_pk

  // AutoJoin rejects invited member, outsider, and cross-org member.
  let eve_inv = make_actor("eve_inv", "member", 61)
  let frank_o2 = make_actor("frank_o2", "member", 62)
  let outsider_m = make_actor("outsider_m", "member", 63)
  let m6_inv =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      6,
      2,
      "alice",
      [alice, bob, carol2_base, dave, eve_inv],
      [
        #("alice", 1),
        #("bob", 1),
        #("carol", 1),
        #("dave", 1),
        #("alice", 2),
        #("bob", 2),
        #("carol", 2),
        #("dave", 2),
        #("eve_inv", 2),
      ],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      5,
      sign_manifest(alice.sign_sk, m6_inv),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m6_inv), m6_inv, None),
    )
  let m6_o2 =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      6,
      2,
      "alice",
      [alice, bob, carol2_base, dave, frank_o2],
      [
        #("alice", 1),
        #("bob", 1),
        #("carol", 1),
        #("dave", 1),
        #("alice", 2),
        #("bob", 2),
        #("carol", 2),
        #("dave", 2),
        #("frank_o2", 2),
      ],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      5,
      sign_manifest(alice.sign_sk, m6_o2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m6_o2), m6_o2, None),
    )
  let m6_out =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      6,
      2,
      "alice",
      [alice, bob, carol2_base, dave, outsider_m],
      [
        #("alice", 1),
        #("bob", 1),
        #("carol", 1),
        #("dave", 1),
        #("alice", 2),
        #("bob", 2),
        #("carol", 2),
        #("dave", 2),
        #("outsider_m", 2),
      ],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      5,
      sign_manifest(alice.sign_sk, m6_out),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m6_out), m6_out, None),
    )

  // P0-1: plain member carol CANNOT kick active owner alice (or active admin bob) and self-promote!
  let carol_owner = TestActor(..carol2_base, role: "owner")
  let coup_all =
    build_manifest_cbor(nonce, Some("org_1"), 6, 3, "alice", [carol_owner], [
      #("carol", 1),
      #("carol", 2),
      #("carol", 3),
    ])
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      5,
      sign_manifest(carol2_base.sign_sk, coup_all),
      v4_store.RemoveMemberAndRekey(
        ["alice", "bob", "dave"],
        Some("carol"),
        3,
        v4_afk_auth.sha256_hex(coup_all),
        coup_all,
      ),
    )
  let coup_owner_only =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      6,
      3,
      "alice",
      [bob, carol_owner, dave],
      [
        #("bob", 1),
        #("carol", 1),
        #("dave", 1),
        #("bob", 2),
        #("carol", 2),
        #("dave", 2),
        #("bob", 3),
        #("carol", 3),
        #("dave", 3),
      ],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      5,
      sign_manifest(carol2_base.sign_sk, coup_owner_only),
      v4_store.RemoveMemberAndRekey(
        ["alice"],
        Some("carol"),
        3,
        v4_afk_auth.sha256_hex(coup_owner_only),
        coup_owner_only,
      ),
    )
  // Admin bob also CANNOT kick active owner alice and self-promote!
  let coup_admin =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      6,
      3,
      "alice",
      [bob_owner, carol2_base, dave],
      [
        #("bob", 1),
        #("carol", 1),
        #("dave", 1),
        #("bob", 2),
        #("carol", 2),
        #("dave", 2),
        #("bob", 3),
        #("carol", 3),
        #("dave", 3),
      ],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "bob",
      5,
      sign_manifest(bob.sign_sk, coup_admin),
      v4_store.RemoveMemberAndRekey(
        ["alice"],
        Some("bob"),
        3,
        v4_afk_auth.sha256_hex(coup_admin),
        coup_admin,
      ),
    )

  // Once owner alice departs via AFK ID (pending_removals), plain member carol STILL cannot kick active admin bob!
  let assert Ok(True) =
    v4_store.mark_member_removed_for_rekey(storage, vid, "alice")
  let coup_admin_left =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      6,
      3,
      "alice",
      [carol_owner, dave],
      [
        #("carol", 1),
        #("dave", 1),
        #("carol", 2),
        #("dave", 2),
        #("carol", 3),
        #("dave", 3),
      ],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      5,
      sign_manifest(carol2_base.sign_sk, coup_admin_left),
      v4_store.RemoveMemberAndRekey(
        ["alice", "bob"],
        Some("carol"),
        3,
        v4_afk_auth.sha256_hex(coup_admin_left),
        coup_admin_left,
      ),
    )

  // Once admin bob ALSO departs via AFK ID (both owner & admin in pending_removals),
  // plain member carol legitimately succeeds in emergency succession while preserving surviving epoch history!
  let assert Ok(True) =
    v4_store.mark_member_removed_for_rekey(storage, vid, "bob")
  let m6_succ =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      6,
      3,
      "alice",
      [carol_owner, dave],
      [
        #("carol", 1),
        #("dave", 1),
        #("carol", 2),
        #("dave", 2),
        #("carol", 3),
        #("dave", 3),
      ],
    )
  let assert Ok(#(h6, _, True, removed)) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      5,
      sign_manifest(carol2_base.sign_sk, m6_succ),
      v4_store.RemoveMemberAndRekey(
        ["alice", "bob"],
        Some("carol"),
        3,
        v4_afk_auth.sha256_hex(m6_succ),
        m6_succ,
      ),
    )
  let assert True = !h6.rekey_pending && list.length(removed) == 2

  // Cross-removal pin mismatch blocks bob rejoining with swapped enc_pk.
  let evil_rejoin =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      7,
      3,
      "alice",
      [carol_owner, dave, bob_evil],
      [
        #("carol", 1),
        #("dave", 1),
        #("carol", 2),
        #("dave", 2),
        #("carol", 3),
        #("dave", 3),
        #("bob", 3),
      ],
    )
  let assert Error(v4_store.PinnedKeyMismatch("bob")) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      6,
      sign_manifest(carol2_base.sign_sk, evil_rejoin),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(evil_rejoin), evil_rejoin, None),
    )

  // Single-owner vault member removed & re-added via AutoJoin clears rekey_pending!
  let m_bob =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      7,
      3,
      "alice",
      [carol_owner, dave, bob],
      [
        #("carol", 1),
        #("dave", 1),
        #("carol", 2),
        #("dave", 2),
        #("carol", 3),
        #("dave", 3),
        #("bob", 3),
      ],
    )
  let assert Ok(_) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      6,
      sign_manifest(carol2_base.sign_sk, m_bob),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m_bob), m_bob, None),
    )
  let assert Ok(True) =
    v4_store.mark_member_removed_for_rekey(storage, vid, "bob")
  let assert Ok(#(re_head, _)) = v4_store.read_head(storage, vid)
  let assert True = re_head.rekey_pending
  let m_bob_back =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      8,
      3,
      "alice",
      [carol_owner, dave, bob],
      [
        #("carol", 1),
        #("dave", 1),
        #("carol", 2),
        #("dave", 2),
        #("carol", 3),
        #("dave", 3),
        #("bob", 3),
      ],
    )
  let assert Ok(#(unfrozen, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      7,
      sign_manifest(carol2_base.sign_sk, m_bob_back),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m_bob_back), m_bob_back, None),
    )
  let assert True = !unfrozen.rekey_pending && unfrozen.pending_removals == []

  // Also test admin emergency succession when only owner departed.
  let assert Ok(True) =
    v4_store.mark_member_removed_for_rekey(storage, vid, "carol")
  let bob_succ_m =
    build_manifest_cbor(nonce, Some("org_1"), 9, 4, "alice", [dave, bob_owner], [
      #("dave", 1),
      #("dave", 2),
      #("dave", 3),
      #("dave", 4),
      #("bob", 3),
      #("bob", 4),
    ])
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "dave",
      8,
      sign_manifest(dave.sign_sk, bob_succ_m),
      v4_store.RemoveMemberAndRekey(
        ["carol"],
        Some("bob"),
        4,
        v4_afk_auth.sha256_hex(bob_succ_m),
        bob_succ_m,
      ),
    )
  let assert Ok(#(h9, _, True, ["carol"])) =
    v4_store.update_manifest(
      storage,
      vid,
      "bob",
      8,
      sign_manifest(bob.sign_sk, bob_succ_m),
      v4_store.RemoveMemberAndRekey(
        ["carol"],
        Some("bob"),
        4,
        v4_afk_auth.sha256_hex(bob_succ_m),
        bob_succ_m,
      ),
    )
  let assert True = !h9.rekey_pending

  // Real 37 -> 38 member staged manifest commit succeeds!
  let extras =
    list.map(int_range(1, 36), fn(i) {
      make_actor("usr_m_" <> int.to_string(i), "member", { i % 200 } + 10)
    })
  list.each(extras, fn(m) {
    let assert Ok(_) = v4_store.add_org_member(storage, "org_1", m.sub)
  })
  let hist_38 = [#("dave", 1), #("dave", 2), #("dave", 3), #("bob", 3)]
  let #(h37, members37) =
    list.fold(list.take(extras, 35), #(h9, [dave, bob_owner]), fn(acc, m) {
      let #(cur_h, cur_members) = acc
      let next_members = list.append(cur_members, [m])
      let next_keys =
        list.append(hist_38, list.map(next_members, fn(x) { #(x.sub, 4) }))
      let next_rev = cur_h.manifest_rev + 1
      let mc =
        build_manifest_cbor(
          nonce,
          Some("org_1"),
          next_rev,
          4,
          "alice",
          next_members,
          next_keys,
        )
      let assert Ok(#(nh, _, False, [])) =
        v4_store.update_manifest(
          storage,
          vid,
          "bob",
          cur_h.manifest_rev,
          sign_manifest(bob.sign_sk, mc),
          v4_store.AutoJoin(v4_afk_auth.sha256_hex(mc), mc, None),
        )
      #(nh, next_members)
    })
  let assert True = list.length(h37.members) == 37
  let assert Ok(m38_member) = list.last(extras)
  let all38 = list.append(members37, [m38_member])
  let keys38 = list.append(hist_38, list.map(all38, fn(m) { #(m.sub, 4) }))
  let m38 =
    build_manifest_cbor(
      nonce,
      Some("org_1"),
      h37.manifest_rev + 1,
      4,
      "alice",
      all38,
      keys38,
    )
  let assert Ok(staged_hash) = v4_store.stage_manifest(storage, vid, m38)
  let assert Ok(got_staged) =
    v4_store.read_staged_manifest(storage, vid, staged_hash)
  let assert True = got_staged == m38 && bit_array.byte_size(m38) > 100_000
  let assert Ok(#(h38, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "bob",
      h37.manifest_rev,
      sign_manifest(bob.sign_sk, got_staged),
      v4_store.AutoJoin(staged_hash, got_staged, None),
    )
  let assert True =
    list.length(h38.members) == 38 && h38.manifest_rev == h37.manifest_rev + 1
  let assert Ok(m38_marker) = v4_store.read_log(storage, vid, h38.seq)
  let assert True =
    string.contains(
      bit_array.to_string(m38_marker) |> result.unwrap(""),
      "\"manifest\"",
    )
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
  let m1 =
    build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) = v4_store.add_org_member(storage, "org_1", "alice")
  let assert Ok(_) = v4_store.add_org_member(storage, "org_1", "bob")
  let assert Ok(_) =
    v4_store.create_vault(
      storage,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      False,
    )
  let m2 =
    build_manifest_cbor(nonce, Some("org_1"), 2, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let assert Ok(_) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      1,
      sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2, None),
    )

  let assert Ok(#(caller_pk, caller_sk)) = v4_afk_auth.mldsa87_generate_key()
  let disk_hash = v4_afk_auth.sha256_hex(repeat_byte(1216, 77))
  let reg_body =
    v4_approvals.encode_caller_reg_body(vid, "bob_bot", disk_hash, caller_pk)
  let assert Ok(reg_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      bob.sign_sk,
      <<"droppass/p4-caller-reg/v4":utf8>>,
      reg_body,
    )
  let assert Ok(#(_, ctok)) =
    v4_approvals.register_caller(
      storage,
      vid,
      "bob_bot",
      disk_hash,
      caller_pk,
      reg_sig,
      "bob",
    )

  let eph = repeat_byte(1216, 8)
  let env = <<"opaque-req-env":utf8>>
  let base_req =
    v4_approvals.ApprovalRecord(
      req_id: "req_r4_1",
      vault_id: vid,
      caller_id: "bob_bot",
      source: "monoid_chat",
      grant_kind: "once",
      request_envelope: v4_afk_auth.b64url_encode(env),
      created_at: 1000,
      ttl_secs: 600,
      req_eph_pk_hash: "",
      req_eph_pk_b64: v4_afk_auth.b64url_encode(eph),
      eph_is_memory_only: True,
      caller_signature: "",
      caller_sign_pk: "",
      registered_by: "",
      registration_sig: "",
      status: v4_approvals.Pending,
    )
  let make_signed_req = fn(req: v4_approvals.ApprovalRecord) {
    let assert Ok(req_body) =
      v4_approvals.encode_approval_request_sign_body(req, env, eph)
    let assert Ok(req_sig) =
      v4_afk_auth.mldsa87_sign_domain(
        caller_sk,
        <<"droppass/p4-approval-req/v4":utf8>>,
        req_body,
      )
    v4_approvals.ApprovalRecord(
      ..req,
      caller_signature: v4_afk_auth.b64url_encode(req_sig),
    )
  }
  let oversized =
    make_signed_req(
      v4_approvals.ApprovalRecord(..base_req, source: string.repeat("界", 86)),
    )
  let assert Error(v4_approvals.InvalidRequest("invalid_source")) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      oversized,
      1005,
    )
  let inbox = process.new_subject()
  let channel = v4_approvals.approval_channel(vid)
  let assert Ok(_) =
    sync_events.subscribe(sync_events.Local, channel, fn(payload) {
      process.send(inbox, payload)
    })
  v4_approvals.broadcast(sync_events.Local, vid, string.repeat("x", 4097))
  let boundary = string.repeat("x", 4096)
  v4_approvals.broadcast(sync_events.Local, vid, boundary)
  let assert Ok(delivered) = process.receive(inbox, 1000)
  let assert True = delivered == boundary
  sync_events.unsubscribe(sync_events.Local, channel)
  let signed_req = make_signed_req(base_req)

  // P1-B: poisoned millisecond created_at rejected (> ±300s clock skew)!
  let poisoned =
    make_signed_req(
      v4_approvals.ApprovalRecord(
        ..base_req,
        req_id: "req_ms",
        created_at: 1_000_000,
      ),
    )
  let assert Error(v4_approvals.InvalidRequest("invalid_approval_request")) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      poisoned,
      1000,
    )

  // P0-B: submitted approval embeds caller credential fields!
  let assert Ok(saved) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      signed_req,
      1005,
    )
  let assert True =
    saved.registered_by == "bob"
    && saved.caller_sign_pk != ""
    && saved.registration_sig != ""

  // PreconditionFailed on put_if_none_match MUST NOT delete an existing pending slot!
  // 1) Fast-path idempotent retry with exact same signed request returns Ok and keeps slot intact.
  let assert Ok(dup_ok) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      signed_req,
      1006,
    )
  let assert True = dup_ok.req_id == "req_r4_1"
  // 2) Simulated PreconditionFailed race on identical retry returns Ok and keeps slot intact.
  let miss_dup = process.new_subject()
  process.send(miss_dup, True)
  let dup_race_store =
    port.Storage(..storage, read_object: fn(path) {
      case path == v4_approvals.approval_path("req_r4_1") {
        True -> {
          let assert Ok(first) = process.receive(miss_dup, 0)
          process.send(miss_dup, False)
          case first {
            True -> Error(port.NotFound)
            False -> storage.read_object(path)
          }
        }
        False -> storage.read_object(path)
      }
    })
  let assert Ok(dup_race_ok) =
    v4_approvals.submit_approval(
      dup_race_store,
      sync_events.Local,
      ctok,
      signed_req,
      1006,
    )
  let assert True = dup_race_ok.req_id == "req_r4_1"
  // 3) Simulated PreconditionFailed race with conflicting payload returns AlreadyExists and keeps slot intact.
  let miss_once = process.new_subject()
  process.send(miss_once, True)
  let race_store =
    port.Storage(..storage, read_object: fn(path) {
      case path == v4_approvals.approval_path("req_r4_1") {
        True -> {
          let assert Ok(first) = process.receive(miss_once, 0)
          process.send(miss_once, False)
          case first {
            True -> Error(port.NotFound)
            False -> storage.read_object(path)
          }
        }
        False -> storage.read_object(path)
      }
    })
  let conflict_req =
    make_signed_req(
      v4_approvals.ApprovalRecord(
        ..base_req,
        req_id: "req_r4_1",
        source: "other_source",
      ),
    )
  let assert Error(v4_approvals.AlreadyExists) =
    v4_approvals.submit_approval(
      race_store,
      sync_events.Local,
      ctok,
      conflict_req,
      1006,
    )
  let assert Ok([still_r4_1]) =
    v4_approvals.list_pending_approvals(storage, vid, 1010)
  let assert True = still_r4_1.req_id == "req_r4_1"

  // TTL bounds enforced uniformly on crafted stored records (0 and >86400 rejected).
  let assert Error(v4_approvals.InvalidRequest("invalid_approval_request")) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      make_signed_req(
        v4_approvals.ApprovalRecord(
          ..base_req,
          req_id: "req_ttl_0",
          ttl_secs: 0,
        ),
      ),
      1005,
    )
  let assert Error(v4_approvals.InvalidRequest("invalid_approval_request")) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      make_signed_req(
        v4_approvals.ApprovalRecord(
          ..base_req,
          req_id: "req_ttl_hi",
          ttl_secs: 86_401,
        ),
      ),
      1005,
    )
  let assert Ok(raw_r4_1) =
    storage.read_object(v4_approvals.approval_path("req_r4_1"))
  let tampered_ttl =
    string.replace(
      bit_array.to_string(raw_r4_1.bytes) |> result.unwrap(""),
      "\"ttl_secs\":600",
      "\"ttl_secs\":86401",
    )
  let bad_ttl_store =
    port.Storage(..storage, read_object: fn(path) {
      case path == v4_approvals.approval_path("req_r4_1") {
        True ->
          Ok(port.StoredObject(
            bit_array.from_string(tampered_ttl),
            raw_r4_1.etag,
          ))
        False -> storage.read_object(path)
      }
    })
  let assert Error(v4_approvals.InvalidRequest("invalid_approval_ttl")) =
    v4_approvals.put_approval_blob(
      bad_ttl_store,
      "req_r4_1",
      "bad_ttl_b",
      <<"x":utf8>>,
      None,
      1010,
    )

  // Validity window: created_at <= now < created_at + ttl_secs enforced uniformly.
  let future_req =
    make_signed_req(
      v4_approvals.ApprovalRecord(
        ..base_req,
        req_id: "req_not_yet",
        created_at: 1030,
        ttl_secs: 60,
      ),
    )
  let assert Error(v4_approvals.InvalidRequest("approval_not_yet_valid")) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      future_req,
      1000,
    )
  let assert Ok(_) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      future_req,
      1030,
    )
  let ny_body =
    v4_approvals.encode_approval_response_sign_body(
      "req_not_yet",
      vid,
      "denied",
      "alice",
      <<"r":utf8>>,
    )
  let assert Ok(ny_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-approval-resp/v4":utf8>>,
      ny_body,
    )
  let assert Error(v4_approvals.InvalidRequest("approval_not_yet_valid")) =
    v4_approvals.decide_approval(
      storage,
      sync_events.Local,
      "req_not_yet",
      "denied",
      "alice",
      v4_afk_auth.b64url_encode(<<"r":utf8>>),
      v4_afk_auth.b64url_encode(ny_sig),
      None,
      None,
      None,
      1029,
    )
  let assert Error(v4_approvals.InvalidRequest("approval_not_yet_valid")) =
    v4_approvals.put_approval_blob(
      storage,
      "req_not_yet",
      "ny_b",
      <<"x":utf8>>,
      None,
      1029,
    )
  let expired_submit =
    make_signed_req(
      v4_approvals.ApprovalRecord(
        ..base_req,
        req_id: "req_already_exp",
        created_at: 990,
        ttl_secs: 5,
      ),
    )
  let assert Error(v4_approvals.Expired) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      expired_submit,
      1000,
    )

  // Idempotent retry of a valid pending approval repairs a missing pending_index entry.
  let assert Ok(idx_before_del) =
    storage.read_object(v4_approvals.pending_index_path(vid))
  let assert Ok(_) = storage.delete(v4_approvals.pending_index_path(vid))
  let assert Ok([]) = v4_approvals.list_pending_approvals(storage, vid, 1006)
  let assert Ok(_) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      signed_req,
      1006,
    )
  let assert Ok(repaired_list) =
    v4_approvals.list_pending_approvals(storage, vid, 1006)
  let assert True = list.any(repaired_list, fn(r) { r.req_id == "req_r4_1" })
  let assert Ok(_) =
    storage.put_if_match(
      v4_approvals.pending_index_path(vid),
      {
        let assert Ok(cur) =
          storage.read_object(v4_approvals.pending_index_path(vid))
        cur.etag
      },
      idx_before_del.bytes,
    )

  // Expired pending blob upload rejected (410), transient 503 MUST NOT delete
  // the shared pending slot, unexpired reservation kept on NotFound, and cross-vault pollution filtered out!
  let assert Error(v4_approvals.Expired) =
    v4_approvals.put_approval_blob(
      storage,
      "req_r4_1",
      "exp_b",
      <<"x":utf8>>,
      None,
      1700,
    )
  let other_vid = string.repeat("c", 32)
  let assert Ok(_) =
    storage.put_if_none_match(
      v4_approvals.pending_index_path(other_vid),
      json.array(
        [
          json.object([
            #("req_id", json.string("req_r4_1")),
            #("expires_at", json.int(9999)),
          ]),
        ],
        fn(x) { x },
      )
        |> json.to_string
        |> bit_array.from_string,
    )
  let assert Ok([]) =
    v4_approvals.list_pending_approvals(storage, other_vid, 1010)
  let fail_put_path = v4_approvals.approval_path("req_fail_slot")
  let fail_put =
    port.Storage(..storage, put_if_none_match: fn(path, bytes) {
      case path == fail_put_path {
        True -> Error(port.ConnectionFailed("boom"))
        False -> storage.put_if_none_match(path, bytes)
      }
    })
  let fail_req =
    make_signed_req(
      v4_approvals.ApprovalRecord(..base_req, req_id: "req_fail_slot"),
    )
  let assert Error(v4_approvals.StorageFailure) =
    v4_approvals.submit_approval(
      fail_put,
      sync_events.Local,
      ctok,
      fail_req,
      1005,
    )
  let assert Ok([only_r4_1]) =
    v4_approvals.list_pending_approvals(storage, vid, 1010)
  let assert True = only_r4_1.req_id == "req_r4_1"
  let assert Ok(idx_obj) =
    storage.read_object(v4_approvals.pending_index_path(vid))
  let assert True =
    string.contains(
      bit_array.to_string(idx_obj.bytes) |> result.unwrap(""),
      "req_fail_slot",
    )

  // OutcomeUnknown on pending_index CAS propagates when unconfirmed, succeeds when read-back confirms.
  let idx_path = v4_approvals.pending_index_path(vid)
  let idx_unk_unconfirmed =
    port.Storage(..storage, put_if_match: fn(path, etag, bytes) {
      case path == idx_path {
        True -> Error(port.OutcomeUnknown("timeout"))
        False -> storage.put_if_match(path, etag, bytes)
      }
    })
  let unk_slot_req =
    make_signed_req(
      v4_approvals.ApprovalRecord(..base_req, req_id: "req_idx_unk"),
    )
  let assert Error(v4_approvals.OutcomeUnknown) =
    v4_approvals.submit_approval(
      idx_unk_unconfirmed,
      sync_events.Local,
      ctok,
      unk_slot_req,
      1005,
    )
  let idx_unk_confirmed =
    port.Storage(..storage, put_if_match: fn(path, etag, bytes) {
      case path == idx_path {
        True -> {
          let _ = storage.put_if_match(path, etag, bytes)
          Error(port.OutcomeUnknown("late_timeout"))
        }
        False -> storage.put_if_match(path, etag, bytes)
      }
    })
  let unk_ok_req =
    make_signed_req(
      v4_approvals.ApprovalRecord(..base_req, req_id: "req_idx_unk_ok"),
    )
  let assert Ok(_) =
    v4_approvals.submit_approval(
      idx_unk_confirmed,
      sync_events.Local,
      ctok,
      unk_ok_req,
      1005,
    )

  // blob_ref requires expected_blob_sha256!
  let resp = <<"sealed-resp":utf8>>
  let resp_b64 = v4_afk_auth.b64url_encode(resp)
  let rbody =
    v4_approvals.encode_approval_response_sign_body(
      "req_r4_1",
      vid,
      "approved",
      "alice",
      resp,
    )
  let assert Ok(rsig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-approval-resp/v4":utf8>>,
      rbody,
    )
  let rsig_b64 = v4_afk_auth.b64url_encode(rsig)
  let assert Ok(bhash) =
    v4_approvals.put_approval_blob(
      storage,
      "req_r4_1",
      "b1",
      <<"enc-blob":utf8>>,
      None,
      1010,
    )
  let assert Error(v4_approvals.InvalidRequest("missing_blob_sha256")) =
    v4_approvals.decide_approval(
      storage,
      sync_events.Local,
      "req_r4_1",
      "approved",
      "alice",
      resp_b64,
      rsig_b64,
      Some("b1"),
      None,
      None,
      1010,
    )

  // OutcomeUnknown propagates when S3 write status is unknown and read-back is still pending!
  let app_path = v4_approvals.approval_path("req_r4_1")
  let unknown_store =
    port.Storage(..storage, put_if_match: fn(path, etag, bytes) {
      case path == app_path {
        True -> Error(port.OutcomeUnknown("timeout"))
        False -> storage.put_if_match(path, etag, bytes)
      }
    })
  let assert Error(v4_approvals.OutcomeUnknown) =
    v4_approvals.decide_approval(
      unknown_store,
      sync_events.Local,
      "req_r4_1",
      "approved",
      "alice",
      resp_b64,
      rsig_b64,
      Some("b1"),
      Some(bhash),
      None,
      1010,
    )

  // Valid approve succeeds.
  let assert Ok(_) =
    v4_approvals.decide_approval(
      storage,
      sync_events.Local,
      "req_r4_1",
      "approved",
      "alice",
      resp_b64,
      rsig_b64,
      Some("b1"),
      Some(bhash),
      None,
      1010,
    )
  // P2-B: non-member probing already-decided request gets NotFound (404), NOT AlreadyDecided!
  let assert Error(v4_approvals.NotFound) =
    v4_approvals.decide_approval(
      storage,
      sync_events.Local,
      "req_r4_1",
      "denied",
      outsider.sub,
      resp_b64,
      rsig_b64,
      None,
      None,
      None,
      1011,
    )
  // Member gets AlreadyDecided.
  let assert Error(v4_approvals.AlreadyDecided(_)) =
    v4_approvals.decide_approval(
      storage,
      sync_events.Local,
      "req_r4_1",
      "denied",
      "bob",
      resp_b64,
      rsig_b64,
      None,
      None,
      None,
      1011,
    )

  // Active standing grant allows submit, idempotent retry re-indexes without un-revoking,
  // and revoking grant blocks BOTH new submit AND approving an already-in-flight request!
  let gbody =
    v4_approvals.encode_plugin_grant_body(
      "g1",
      vid,
      "slack_bot",
      "read:tok",
      "alice",
    )
  let assert Ok(gsig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-plugin-grant/v4":utf8>>,
      gbody,
    )
  let grant =
    v4_approvals.PluginGrant(
      "g1",
      vid,
      "slack_bot",
      "read:tok",
      "alice",
      gsig,
      False,
      1000,
    )
  let pg_idx_path = v4_approvals.plugin_grant_index_path(vid)
  let pg_unk_unconfirmed =
    port.Storage(..storage, put_if_none_match: fn(path, bytes) {
      case path == pg_idx_path {
        True -> Error(port.OutcomeUnknown("timeout"))
        False -> storage.put_if_none_match(path, bytes)
      }
    })
  let assert Error(v4_approvals.OutcomeUnknown) =
    v4_approvals.create_plugin_grant(pg_unk_unconfirmed, grant)
  let pg_unk_confirmed =
    port.Storage(..storage, put_if_none_match: fn(path, bytes) {
      case path == pg_idx_path {
        True -> {
          let _ = storage.put_if_none_match(path, bytes)
          Error(port.OutcomeUnknown("late_timeout"))
        }
        False -> storage.put_if_none_match(path, bytes)
      }
    })
  let assert Ok(_) = v4_approvals.create_plugin_grant(pg_unk_confirmed, grant)
  let stand_req =
    make_signed_req(
      v4_approvals.ApprovalRecord(
        ..base_req,
        req_id: "req_stand_ok",
        grant_kind: "plugin_standing:slack_bot:read:tok",
      ),
    )
  let assert Ok(_) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      stand_req,
      1005,
    )
  let assert Ok(_) = v4_approvals.revoke_plugin_grant(storage, vid, "g1")
  let assert Ok(still_revoked) =
    v4_approvals.create_plugin_grant(storage, grant)
  let assert True = still_revoked.revoked
  let sr_body =
    v4_approvals.encode_approval_response_sign_body(
      "req_stand_ok",
      vid,
      "approved",
      "alice",
      resp,
    )
  let assert Ok(sr_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-approval-resp/v4":utf8>>,
      sr_body,
    )
  let assert Error(v4_approvals.CallerUnauthorized) =
    v4_approvals.decide_approval(
      storage,
      sync_events.Local,
      "req_stand_ok",
      "approved",
      "alice",
      resp_b64,
      v4_afk_auth.b64url_encode(sr_sig),
      None,
      None,
      None,
      1010,
    )
  // Cancelling the in-flight request still succeeds!
  let cr_body =
    v4_approvals.encode_approval_response_sign_body(
      "req_stand_ok",
      vid,
      "cancelled",
      "alice",
      resp,
    )
  let assert Ok(cr_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-approval-resp/v4":utf8>>,
      cr_body,
    )
  let assert Ok(_) =
    v4_approvals.decide_approval(
      storage,
      sync_events.Local,
      "req_stand_ok",
      "cancelled",
      "alice",
      resp_b64,
      v4_afk_auth.b64url_encode(cr_sig),
      None,
      None,
      None,
      1011,
    )

  // BUG-A1: revoking caller also blocks approving an in-flight regular request!
  let inflight =
    make_signed_req(
      v4_approvals.ApprovalRecord(..base_req, req_id: "req_inflight"),
    )
  let assert Ok(_) =
    v4_approvals.submit_approval(
      storage,
      sync_events.Local,
      ctok,
      inflight,
      1005,
    )
  let assert Ok(_) = v4_approvals.revoke_caller(storage, vid, "bob_bot")
  let ir_body =
    v4_approvals.encode_approval_response_sign_body(
      "req_inflight",
      vid,
      "approved",
      "alice",
      resp,
    )
  let assert Ok(ir_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-approval-resp/v4":utf8>>,
      ir_body,
    )
  let assert Error(v4_approvals.CallerUnauthorized) =
    v4_approvals.decide_approval(
      storage,
      sync_events.Local,
      "req_inflight",
      "approved",
      "alice",
      resp_b64,
      v4_afk_auth.b64url_encode(ir_sig),
      None,
      None,
      None,
      1012,
    )
  io.println(
    "v4_approvals_e2e_signed_grants_slots_bug_a1_and_outcome_unknown OK",
  )
}

fn afk_events_sse_chunk_buffer_cursor_and_retry_queue() {
  let p0 = v4_afk_events.new_sse_parser()
  let assert Ok(#([], p1)) =
    v4_afk_events.feed_sse(p0, "data: {\"seq\":7,\"org_id\":\"org_1\",")
  let assert Ok(#([], p2)) =
    v4_afk_events.feed_sse(p1, "\"event_type\":\"member.updated\",")
  let assert Ok(#([evt], _)) =
    v4_afk_events.feed_sse(p2, "\"payload_json\":{\"sub\":\"usr_x\"}}\n\n")
  let assert True =
    evt.seq == 7
    && evt.event_type == "member.updated"
    && evt.sub == Some("usr_x")
  let assert Error("invalid_event_json") =
    v4_afk_events.parse_sse_events("data: {bad-json\n\n")

  // P1-4: member.enrolled status contract ("active" and omitted legacy allowed; "invited" rejected).
  let assert Ok(inv_evt) =
    v4_afk_events.parse_event_json(
      "{\"seq\":10,\"org_id\":\"org_s\",\"event_type\":\"member.enrolled\",\"payload_json\":{\"sub\":\"usr_inv\",\"status\":\"invited\"}}",
    )
  let assert True = inv_evt.status == Some("invited")
  let assert Ok(act_evt) =
    v4_afk_events.parse_event_json(
      "{\"seq\":11,\"org_id\":\"org_s\",\"event_type\":\"member.enrolled\",\"payload_json\":{\"sub\":\"usr_act\",\"status\":\"active\"}}",
    )
  let assert True = act_evt.status == Some("active")
  let assert Ok(leg_evt) =
    v4_afk_events.parse_event_json(
      "{\"seq\":12,\"org_id\":\"org_s\",\"event_type\":\"member.enrolled\",\"payload_json\":{\"sub\":\"usr_leg\"}}",
    )
  let assert True = leg_evt.status == None
  let s_store = mem_storage()
  let assert Ok(_) = v4_afk_events.process_event_at(s_store, inv_evt, 1000)
  let assert Ok(_) = v4_afk_events.process_event_at(s_store, act_evt, 1000)
  let assert Ok(_) = v4_afk_events.process_event_at(s_store, leg_evt, 1000)
  let assert Ok(False) = v4_store.is_org_member(s_store, "org_s", "usr_inv")
  let assert Ok(True) = v4_store.is_org_member(s_store, "org_s", "usr_act")
  let assert Ok(True) = v4_store.is_org_member(s_store, "org_s", "usr_leg")

  // P1-4: cursor MUST NOT advance if remove_org_member fails or if retry_vaults write fails!
  let storage = mem_storage()
  let alice_r = make_actor("usr_x", "owner", 15)
  let nonce_r = string.repeat("4", 32)
  let bad_vid = genesis_vid(nonce_r, Some("org_1"), alice_r)
  let m_r =
    build_manifest_cbor(nonce_r, Some("org_1"), 1, 1, "usr_x", [alice_r], [
      #("usr_x", 1),
    ])
  let assert Ok(_) = v4_store.add_org_member(storage, "org_1", "usr_x")
  let assert Ok(_) =
    v4_store.create_vault(
      storage,
      "usr_x",
      bad_vid,
      nonce_r,
      m_r,
      sign_manifest(alice_r.sign_sk, m_r),
      True,
    )
  let bad_head_path = v4_store.vault_head_path(bad_vid)
  let org_mem_path = v4_store.org_member_path("org_1", "usr_x")
  let fail_org_rm =
    port.Storage(..storage, put_if_match: fn(path, etag, bytes) {
      case path == org_mem_path {
        True -> Error(port.ConnectionFailed("org_down"))
        False -> storage.put_if_match(path, etag, bytes)
      }
    })
  let rm_evt =
    v4_afk_events.AfkEvent(
      2,
      Some("org_1"),
      "member.removed",
      Some("usr_x"),
      None,
      None,
    )
  let assert Error("org_member_remove_failed") =
    v4_afk_events.process_event_at(fail_org_rm, rm_evt, 1000)
  let assert Ok(#(0, _)) = v4_afk_events.read_cursor(storage)

  let fail_both =
    port.Storage(
      ..storage,
      read_object: fn(path) {
        case path == bad_head_path {
          True -> Error(port.ConnectionFailed("corrupt"))
          False -> storage.read_object(path)
        }
      },
      put_if_none_match: fn(path, bytes) {
        case path == "v4/afk_events/retry_vaults" {
          True -> Error(port.ConnectionFailed("retry_down"))
          False -> storage.put_if_none_match(path, bytes)
        }
      },
    )
  let assert Error("retry_queue_write_failed") =
    v4_afk_events.process_event_at(fail_both, rm_evt, 1000)
  let assert Ok(#(0, _)) = v4_afk_events.read_cursor(storage)

  // When retry_vaults write succeeds, cursor advances and retry consumer drains with backoff!
  let flaky =
    port.Storage(..storage, read_object: fn(path) {
      case path == bad_head_path {
        True -> Error(port.ConnectionFailed("corrupt"))
        False -> storage.read_object(path)
      }
    })
  let assert Ok(v4_afk_events.Processed(0, 0, [])) =
    v4_afk_events.process_event_at(flaky, rm_evt, 1000)
  let assert Ok(#(2, _)) = v4_afk_events.read_cursor(storage)
  let assert Ok([entry]) = v4_afk_events.read_retry_vaults(storage)
  let assert True = entry == bad_vid <> ":usr_x"
  // Retry while still failing bumps attempts=1 and schedules backoff +5s.
  let assert Ok(#(0, [])) = v4_afk_events.process_retry_vaults(flaky, 1000)
  let assert Ok([backed_off]) = v4_afk_events.read_retry_entries(storage)
  let assert True = backed_off.attempts == 1 && backed_off.next_retry_at == 1005
  // Before backoff deadline, healthy drain skips it.
  let assert Ok(#(0, [])) = v4_afk_events.process_retry_vaults(storage, 1004)
  // At backoff deadline, healthy drain flags the vault rekey_pending and empties the queue!
  let assert Ok(#(1, [disc_pair])) =
    v4_afk_events.process_retry_vaults(storage, 1005)
  let assert True = disc_pair == #(bad_vid, "usr_x")
  let assert Ok([]) = v4_afk_events.read_retry_entries(storage)
  let assert Ok(#(flagged_head, _)) = v4_store.read_head(storage, bad_vid)
  let assert True = flagged_head.rekey_pending && flagged_head.members == []
  // SSE liveness timeout triggers at 90s of silence (>3 missed 25s keepalives).
  let assert False = v4_events_dialer.should_reconnect_sse(1089, 1000)
  let assert True = v4_events_dialer.should_reconnect_sse(1090, 1000)
  io.println("v4_afk_events_sse_chunk_buffer_cursor_and_retry_queue OK")
}

fn paged_indexes_3000_items_sharding_and_cbor_dos() {
  // P1-8: flat 100,000-element CBOR array, giant declared header, and multi-branch >65,536 rejected immediately.
  let flat_100k =
    bit_array.append(cbor_head(4, 100_000), repeat_byte(100_000, 0x01))
  let assert Error(v4_store.InvalidInput("invalid_manifest_cbor")) =
    v4_store.decode_manifest_cbor(flat_100k)
  let assert Error(v4_store.InvalidInput("invalid_keyset_cbor")) =
    v4_store.decode_keyset_body(flat_100k)
  let fake_huge = cbor_head(4, 1_000_000_000)
  let assert Error(v4_store.InvalidInput("invalid_manifest_cbor")) =
    v4_store.decode_manifest_cbor(fake_huge)
  let branch_7k = bit_array.append(cbor_head(4, 7000), repeat_byte(7000, 0x01))
  let multi_70k =
    bit_array.concat([cbor_head(4, 10), ..list.repeat(branch_7k, 10)])
  let assert Error(v4_store.InvalidInput("invalid_manifest_cbor")) =
    v4_store.decode_manifest_cbor(multi_70k)

  // P0-2 + P1-7: 301 sequential commits crossing 256-entry log page boundary.
  let storage = mem_storage()
  let alice = make_actor("alice", "owner", 7)
  let nonce = string.repeat("7", 32)
  let vid = genesis_vid(nonce, Some("org_1"), alice)
  let m1 =
    build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) = v4_store.add_org_member(storage, "org_1", "alice")
  let assert Ok(#(h0, _)) =
    v4_store.create_vault(
      storage,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      True,
    )

  let rec_x =
    v4_store.CommitRecord(vid, 1, "item_x", "pw", 1, 0, repeat_byte(12, 1), <<
      "ct_x_1":utf8,
    >>)
  let cx_u =
    v4_store.CommitRequest(1, 1, 1, h0.manifest_hash, "alice", [rec_x], <<>>)
  let cx =
    v4_store.CommitRequest(
      ..cx_u,
      author_signature: sign_commit(alice.sign_sk, vid, cx_u),
    )
  let assert Ok(#(h_after_x, _)) =
    v4_store.commit_vault(storage, vid, "alice", cx)
  let expected_log1 = v4_store.encode_commit_log(vid, cx)

  // Write item_y 300 times (seq 2..301).
  let #(h301, last_cy) =
    list.fold(int_range(1, 300), #(h_after_x, cx), fn(acc, i) {
      let #(cur_h, _) = acc
      let seq = i + 1
      let rec_y =
        v4_store.CommitRecord(
          vid,
          1,
          "item_y",
          "pw",
          i,
          i - 1,
          repeat_byte(12, i % 250),
          bit_array.from_string("ct_y_" <> int.to_string(i)),
        )
      let cu =
        v4_store.CommitRequest(
          seq,
          1,
          1,
          cur_h.manifest_hash,
          "alice",
          [rec_y],
          <<>>,
        )
      let signed =
        v4_store.CommitRequest(
          ..cu,
          author_signature: sign_commit(alice.sign_sk, vid, cu),
        )
      let assert Ok(#(next_h, _)) =
        v4_store.commit_vault(storage, vid, "alice", signed)
      #(next_h, signed)
    })
  let assert True = h301.seq == 301 && dict.size(h301.log_page_hashes) == 2
  let assert Ok(got_log1) = v4_store.read_log(storage, vid, 1)
  let assert Ok(got_log301) = v4_store.read_log(storage, vid, 301)
  let assert True = got_log1 == expected_log1
  let assert True = got_log301 == v4_store.encode_commit_log(vid, last_cy)

  // Tampering with log-page 0 fails closed with StorageUnavailable.
  let assert Ok(lp0) = dict.get(h301.log_page_hashes, 0)
  let lp0_path = v4_store.vault_log_page_path(vid, lp0)
  let bad_lp =
    port.Storage(..storage, read_object: fn(path) {
      case path == lp0_path {
        True -> Ok(port.StoredObject(<<"tampered":utf8>>, "etag"))
        False -> storage.read_object(path)
      }
    })
  let assert Error(v4_store.StorageUnavailable) =
    v4_store.read_log(bad_lp, vid, 1)

  // Advance manifest across 260 revisions (crossing old 128 cap AND 256-entry manifest page boundary).
  let #(h_m260, m2_bytes) =
    list.fold(int_range(2, 260), #(h301, <<>>), fn(acc, rev) {
      let #(cur_h, m2_saved) = acc
      let next_epoch = rev
      let alice_v = TestActor(..alice, key_version: rev)
      let mcbor =
        build_manifest_cbor(
          nonce,
          Some("org_1"),
          rev,
          next_epoch,
          "alice",
          [alice_v],
          [#("alice", 1), #("alice", next_epoch)],
        )
      let msig = sign_manifest(alice.sign_sk, mcbor)
      // RotateMemberKeys with same key and bumped version keeps test focused on manifest paging.
      let dummy_rec_pub = valid_x25519_pub("5")
      let rbody =
        v4_store.encode_recovery_endorsement_body(
          "alice",
          rev,
          alice.sign_pk,
          alice.enc_pk,
          dummy_rec_pub,
          alice.rec_pk,
        )
      let assert Ok(rend) =
        v4_afk_auth.mldsa87_sign_domain(
          alice.rec_sk,
          <<"droppass/p4-recovery-endorse/v4":utf8>>,
          rbody,
        )
      let assert Ok(#(next_h, _, False, [])) =
        v4_store.update_manifest(
          storage,
          vid,
          "alice",
          cur_h.manifest_rev,
          msig,
          v4_store.RotateMemberKeys(
            "alice",
            rev,
            dummy_rec_pub,
            None,
            alice.rec_pk,
            rend,
            next_epoch,
            v4_afk_auth.sha256_hex(mcbor),
            mcbor,
          ),
        )
      let saved = case rev == 2 {
        True -> mcbor
        False -> m2_saved
      }
      #(next_h, saved)
    })
  let assert True =
    h_m260.manifest_rev == 260 && dict.size(h_m260.manifest_page_hashes) == 2
  let assert Ok(got_m1) = v4_store.read_manifest(storage, vid, 1)
  let assert Ok(got_m2) = v4_store.read_manifest(storage, vid, 2)
  let assert Ok(got_m260) = v4_store.read_manifest(storage, vid, 260)
  let assert True =
    got_m1.manifest_cbor == m1 && got_m2.manifest_cbor == m2_bytes
  let assert True = got_m260.author_sub == "alice"
  let assert Ok(mp0) = dict.get(h_m260.manifest_page_hashes, 0)
  let mp0_path = v4_store.vault_manifest_page_path(vid, mp0)
  let bad_mp =
    port.Storage(..storage, read_object: fn(path) {
      case path == mp0_path {
        True -> Ok(port.StoredObject(<<"tampered":utf8>>, "etag"))
        False -> storage.read_object(path)
      }
    })
  let assert Error(v4_store.StorageUnavailable) =
    v4_store.read_manifest(bad_mp, vid, 1)

  // Write 3,000 distinct items across 64 version shards and verify head < 32 KiB + RollbackDetected!
  let h_3k =
    list.fold(int_range(0, 59), h_m260, fn(cur_h, batch) {
      let start_id = batch * 50 + 1
      let recs =
        list.map(int_range(start_id, start_id + 49), fn(idx) {
          v4_store.CommitRecord(
            vid,
            cur_h.epoch,
            "it_" <> int.to_string(idx),
            "password",
            1,
            0,
            repeat_byte(12, idx % 250),
            <<"v":utf8>>,
          )
        })
      let cu =
        v4_store.CommitRequest(
          cur_h.seq + 1,
          cur_h.epoch,
          cur_h.manifest_rev,
          cur_h.manifest_hash,
          "alice",
          recs,
          <<>>,
        )
      let signed =
        v4_store.CommitRequest(
          ..cu,
          author_signature: sign_commit(alice.sign_sk, vid, cu),
        )
      let assert Ok(#(next_h, _)) =
        v4_store.commit_vault(storage, vid, "alice", signed)
      next_h
    })
  let head_bytes_len = bit_array.byte_size(v4_store.encode_head(h_3k))
  let assert True = head_bytes_len < 32_768
  let assert True = dict.size(h_3k.ver_shard_hashes) == 64

  // Can still write item 3001!
  let r3001 =
    v4_store.CommitRecord(
      vid,
      h_3k.epoch,
      "it_3001",
      "password",
      1,
      0,
      repeat_byte(12, 3),
      <<"ok":utf8>>,
    )
  let c3001_u =
    v4_store.CommitRequest(
      h_3k.seq + 1,
      h_3k.epoch,
      h_3k.manifest_rev,
      h_3k.manifest_hash,
      "alice",
      [r3001],
      <<>>,
    )
  let c3001 =
    v4_store.CommitRequest(
      ..c3001_u,
      author_signature: sign_commit(alice.sign_sk, vid, c3001_u),
    )
  let assert Ok(#(h_3001, _)) =
    v4_store.commit_vault(storage, vid, "alice", c3001)

  // Replaying old ver=1 (base_ver=0) on any old item returns RollbackDetected (409)!
  list.each(["it_1", "it_1500", "it_3000", "item_x"], fn(old_id) {
    let field = case old_id == "item_x" {
      True -> "pw"
      False -> "password"
    }
    let replay_r =
      v4_store.CommitRecord(
        vid,
        h_3001.epoch,
        old_id,
        field,
        1,
        0,
        repeat_byte(12, 9),
        <<"evil":utf8>>,
      )
    let rep_u =
      v4_store.CommitRequest(
        h_3001.seq + 1,
        h_3001.epoch,
        h_3001.manifest_rev,
        h_3001.manifest_hash,
        "alice",
        [replay_r],
        <<>>,
      )
    let rep =
      v4_store.CommitRequest(
        ..rep_u,
        author_signature: sign_commit(alice.sign_sk, vid, rep_u),
      )
    let assert Error(v4_store.RollbackDetected) =
      v4_store.commit_vault(storage, vid, "alice", rep)
  })

  // Missing/tampered version shard fails closed with StorageUnavailable (never resets to 0).
  let b1 = v4_store.version_shard_bucket("it_1", "password")
  let assert Ok(b1_hash) = dict.get(h_3001.ver_shard_hashes, b1)
  let b1_path = v4_store.vault_ver_shard_path(vid, b1, b1_hash)
  let bad_shard =
    port.Storage(..storage, read_object: fn(path) {
      case path == b1_path {
        True -> Error(port.NotFound)
        False -> storage.read_object(path)
      }
    })
  let replay_1 =
    v4_store.CommitRecord(
      vid,
      h_3001.epoch,
      "it_1",
      "password",
      1,
      0,
      repeat_byte(12, 9),
      <<"evil":utf8>>,
    )
  let rep1_u =
    v4_store.CommitRequest(
      h_3001.seq + 1,
      h_3001.epoch,
      h_3001.manifest_rev,
      h_3001.manifest_hash,
      "alice",
      [replay_1],
      <<>>,
    )
  let rep1 =
    v4_store.CommitRequest(
      ..rep1_u,
      author_signature: sign_commit(alice.sign_sk, vid, rep1_u),
    )
  let assert Error(v4_store.StorageUnavailable) =
    v4_store.commit_vault(bad_shard, vid, "alice", rep1)

  io.println(
    "v4_paged_indexes_3000_items_sharding_and_cbor_dos OK (head_bytes="
    <> int.to_string(head_bytes_len)
    <> ")",
  )
}

fn empty_vault_reentry_after_all_departed() {
  let storage = mem_storage()
  let alice = make_actor("alice", "owner", 19)
  let alice_swapped = TestActor(..alice, enc_pk: repeat_byte(1216, 88))
  let nonce = string.repeat("8", 32)
  let vid = genesis_vid(nonce, Some("org_1"), alice)
  let m1 =
    build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(#(h1, _)) =
    v4_store.create_vault(
      storage,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      True,
    )

  // Alice leaves org via AFK ID -> vault members become empty, rekey_pending=True.
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.removed",
        Some("alice"),
        None,
        None,
      ),
    )
  let assert Ok(#(h_empty, _)) = v4_store.read_head(storage, vid)
  let assert True =
    h_empty.members == []
    && h_empty.pending_removals == ["alice"]
    && h_empty.rekey_pending

  let m2 =
    build_manifest_cbor(nonce, Some("org_1"), 2, 2, "alice", [alice], [
      #("alice", 1),
      #("alice", 2),
    ])
  // Before re-enrollment -> Forbidden.
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h1.manifest_rev,
      sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2, None),
    )
  // Invited status -> STILL Forbidden.
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        3,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("invited"),
      ),
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h1.manifest_rev,
      sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2, None),
    )
  // Active re-enrollment with swapped keys -> PinnedKeyMismatch!
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        4,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let m2_evil =
    build_manifest_cbor(nonce, Some("org_1"), 2, 2, "alice", [alice_swapped], [
      #("alice", 1),
      #("alice", 2),
    ])
  let assert Error(v4_store.PinnedKeyMismatch("alice")) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h1.manifest_rev,
      sign_manifest(alice.sign_sk, m2_evil),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2_evil), m2_evil, None),
    )
  // Active re-enrollment with original pinned keys at epoch+1, rev+1 -> OK (succession=True)!
  let assert Ok(#(h2, _, True, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h1.manifest_rev,
      sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2, None),
    )
  let assert True =
    h2.epoch == 2
    && h2.manifest_rev == 2
    && !h2.rekey_pending
    && h2.pending_removals == []
    && list.length(h2.members) == 1
  let assert Ok(m2_entry) = v4_store.read_manifest(storage, vid, 2)
  let assert True = m2_entry.succession
  // Can commit again at epoch 2!
  let rec =
    v4_store.CommitRecord(vid, 2, "it_after", "pw", 1, 0, repeat_byte(12, 4), <<
      "rejoined":utf8,
    >>)
  let cu =
    v4_store.CommitRequest(
      h2.seq + 1,
      2,
      2,
      h2.manifest_hash,
      "alice",
      [rec],
      <<>>,
    )
  let cs =
    v4_store.CommitRequest(
      ..cu,
      author_signature: sign_commit(alice.sign_sk, vid, cu),
    )
  let assert Ok(_) = v4_store.commit_vault(storage, vid, "alice", cs)

  // Multi-member empty-vault re-entry clears ALL pending_removals while keeping
  // other departed member in removed_members and pinned_keys.
  let st2 = mem_storage()
  let bob = make_actor("bob", "member", 29)
  let nonce2 = string.repeat("a", 32)
  let vid2 = genesis_vid(nonce2, Some("org_1"), alice)
  let m2_1 =
    build_manifest_cbor(nonce2, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      st2,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      st2,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.enrolled",
        Some("bob"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(#(v2h1, _)) =
    v4_store.create_vault(
      st2,
      "alice",
      vid2,
      nonce2,
      m2_1,
      sign_manifest(alice.sign_sk, m2_1),
      True,
    )
  let m2_2 =
    build_manifest_cbor(nonce2, Some("org_1"), 2, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let assert Ok(_) =
    v4_store.update_manifest(
      st2,
      vid2,
      "alice",
      v2h1.manifest_rev,
      sign_manifest(alice.sign_sk, m2_2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2_2), m2_2, None),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      st2,
      v4_afk_events.AfkEvent(
        3,
        Some("org_1"),
        "member.removed",
        Some("alice"),
        None,
        None,
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      st2,
      v4_afk_events.AfkEvent(
        4,
        Some("org_1"),
        "member.removed",
        Some("bob"),
        None,
        None,
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      st2,
      v4_afk_events.AfkEvent(
        5,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let m2_re =
    build_manifest_cbor(nonce2, Some("org_1"), 3, 2, "alice", [alice], [
      #("alice", 1),
      #("alice", 2),
    ])
  let assert Ok(#(v2h3, _, True, [])) =
    v4_store.update_manifest(
      st2,
      vid2,
      "alice",
      2,
      sign_manifest(alice.sign_sk, m2_re),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2_re), m2_re, None),
    )
  let assert True =
    v2h3.pending_removals == []
    && !v2h3.rekey_pending
    && list.contains(v2h3.removed_members, "bob")
    && dict.has_key(v2h3.pinned_keys, "bob")

  // Empty-vault re-entry with recovery-endorsed rotated keys via RotateMemberKeys.
  let assert Ok(_) =
    v4_afk_events.process_event(
      st2,
      v4_afk_events.AfkEvent(
        6,
        Some("org_1"),
        "member.removed",
        Some("alice"),
        None,
        None,
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      st2,
      v4_afk_events.AfkEvent(
        7,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let alice_rot = TestActor(..make_actor("alice", "owner", 55), key_version: 2)
  let rot_rec_pub = valid_x25519_pub("6")
  let rot_body =
    v4_store.encode_recovery_endorsement_body(
      "alice",
      2,
      alice_rot.sign_pk,
      alice_rot.enc_pk,
      rot_rec_pub,
      alice_rot.rec_pk,
    )
  let assert Ok(rot_end) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.rec_sk,
      <<"droppass/p4-recovery-endorse/v4":utf8>>,
      rot_body,
    )
  let m2_rot =
    build_manifest_cbor(nonce2, Some("org_1"), 4, 3, "alice", [alice_rot], [
      #("alice", 3),
    ])
  // Wrong prev_rec_pk rejected with PinnedKeyMismatch.
  let assert Error(v4_store.PinnedKeyMismatch("alice")) =
    v4_store.update_manifest(
      st2,
      vid2,
      "alice",
      3,
      sign_manifest(alice_rot.sign_sk, m2_rot),
      v4_store.RotateMemberKeys(
        "alice",
        2,
        rot_rec_pub,
        Some(alice_rot.rec_pk),
        alice_rot.rec_pk,
        rot_end,
        3,
        v4_afk_auth.sha256_hex(m2_rot),
        m2_rot,
      ),
    )
  let assert Ok(#(v2h4, _, True, [])) =
    v4_store.update_manifest(
      st2,
      vid2,
      "alice",
      3,
      sign_manifest(alice_rot.sign_sk, m2_rot),
      v4_store.RotateMemberKeys(
        "alice",
        2,
        rot_rec_pub,
        Some(alice_rot.rec_pk),
        alice.rec_pk,
        rot_end,
        3,
        v4_afk_auth.sha256_hex(m2_rot),
        m2_rot,
      ),
    )
  let assert True =
    v2h4.epoch == 3
    && !v2h4.rekey_pending
    && v2h4.pending_removals == []
    && dict.get(v2h4.member_key_versions, "alice") == Ok(2)
    && dict.get(v2h4.pinned_keys, "alice")
    == Ok(v4_store.MemberPin(
      v4_afk_auth.sha256_hex(alice_rot.enc_pk),
      v4_afk_auth.sha256_hex(alice_rot.sign_pk),
      v4_afk_auth.sha256_hex(alice_rot.rec_pk),
      2,
    ))
  io.println("v4_empty_vault_reentry_after_all_departed OK")
}

fn grind_bucket_names(
  bucket: Int,
  field: String,
  from: Int,
  n: Int,
  acc: List(String),
) -> List(String) {
  case n <= 0 {
    True -> acc
    False -> {
      let id = int.to_base36(from)
      case v4_store.version_shard_bucket(id, field) == bucket {
        True -> grind_bucket_names(bucket, field, from + 1, n - 1, [id, ..acc])
        False -> grind_bucket_names(bucket, field, from + 1, n, acc)
      }
    }
  }
}

fn after_read_hook(
  storage: port.Storage,
  target_path: String,
  trigger_n: Int,
  hook: fn() -> Nil,
) -> port.Storage {
  let counter = process.new_subject()
  process.send(counter, 0)
  port.Storage(..storage, read_object: fn(path) {
    let res = storage.read_object(path)
    case path == target_path {
      False -> Nil
      True -> {
        let assert Ok(seen) = process.receive(counter, 0)
        let next = seen + 1
        process.send(counter, next)
        case next == trigger_n {
          True -> hook()
          False -> Nil
        }
      }
    }
    res
  })
}

fn round2_shard_overflow_and_head_completeness() {
  // P0-N1 / P1 #5: 16,385 rows in a SINGLE version shard bucket (crossing 65,536 CBOR items).
  let storage = mem_storage()
  let alice = make_actor("alice", "owner", 31)
  let bob = make_actor("bob", "member", 32)
  let nonce = string.repeat("b", 32)
  let vid = genesis_vid(nonce, Some("org_1"), alice)
  let m1 =
    build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.enrolled",
        Some("bob"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(#(h0, _)) =
    v4_store.create_vault(
      storage,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      True,
    )
  let m2 =
    build_manifest_cbor(nonce, Some("org_1"), 2, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let assert Ok(#(h1, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h0.manifest_rev,
      sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2, None),
    )

  let prod_r =
    v4_store.CommitRecord(
      vid,
      1,
      "prod-db",
      "password",
      1,
      0,
      repeat_byte(12, 1),
      <<"p1":utf8>>,
    )
  let c1_u =
    v4_store.CommitRequest(
      h1.seq + 1,
      1,
      h1.manifest_rev,
      h1.manifest_hash,
      "alice",
      [prod_r],
      <<>>,
    )
  let c1 =
    v4_store.CommitRequest(
      ..c1_u,
      author_signature: sign_commit(alice.sign_sk, vid, c1_u),
    )
  let assert Ok(#(h_prod, _)) = v4_store.commit_vault(storage, vid, "alice", c1)

  let bucket = v4_store.version_shard_bucket("prod-db", "password")
  let names = grind_bucket_names(bucket, "a", 0, 16_384, [])
  let send_batch = fn(
    cur_h: v4_store.VaultHead,
    actor: TestActor,
    ids: List(String),
  ) {
    let recs =
      list.map(ids, fn(id) {
        v4_store.CommitRecord(vid, cur_h.epoch, id, "a", 1, 0, <<>>, <<>>)
      })
    let cu =
      v4_store.CommitRequest(
        cur_h.seq + 1,
        cur_h.epoch,
        cur_h.manifest_rev,
        cur_h.manifest_hash,
        actor.sub,
        recs,
        <<>>,
      )
    let cs =
      v4_store.CommitRequest(
        ..cu,
        author_signature: sign_commit(actor.sign_sk, vid, cu),
      )
    let assert Ok(#(nh, _)) = v4_store.commit_vault(storage, vid, actor.sub, cs)
    nh
  }
  let h_15k = send_batch(h_prod, bob, list.take(names, 15_000))
  let h_16k = send_batch(h_15k, bob, list.drop(names, 15_000))
  // Bucket holds 16,385 rows (>65,536 flat CBOR items) yet head stays tiny and prod-db updates cleanly!
  let assert True = bit_array.byte_size(v4_store.encode_head(h_16k)) < 32_768
  let prod_r2 =
    v4_store.CommitRecord(
      vid,
      1,
      "prod-db",
      "password",
      2,
      1,
      repeat_byte(12, 2),
      <<"p2":utf8>>,
    )
  let c2_u =
    v4_store.CommitRequest(
      h_16k.seq + 1,
      1,
      h_16k.manifest_rev,
      h_16k.manifest_hash,
      "alice",
      [prod_r2],
      <<>>,
    )
  let c2 =
    v4_store.CommitRequest(
      ..c2_u,
      author_signature: sign_commit(alice.sign_sk, vid, c2_u),
    )
  let assert Ok(#(h_after, _)) =
    v4_store.commit_vault(storage, vid, "alice", c2)
  // Replaying ver=1 on prod-db OR any of the 16,384 ground rows still returns RollbackDetected!
  let assert Ok(sample_name) = list.first(names)
  let rep_prod_u =
    v4_store.CommitRequest(
      h_after.seq + 1,
      1,
      h_after.manifest_rev,
      h_after.manifest_hash,
      "alice",
      [prod_r],
      <<>>,
    )
  let rep_prod =
    v4_store.CommitRequest(
      ..rep_prod_u,
      author_signature: sign_commit(alice.sign_sk, vid, rep_prod_u),
    )
  let assert Error(v4_store.RollbackDetected) =
    v4_store.commit_vault(storage, vid, "alice", rep_prod)
  let rep_g = v4_store.CommitRecord(vid, 1, sample_name, "a", 1, 0, <<>>, <<>>)
  let rep_g_u =
    v4_store.CommitRequest(
      h_after.seq + 1,
      1,
      h_after.manifest_rev,
      h_after.manifest_hash,
      "bob",
      [rep_g],
      <<>>,
    )
  let rep_g_s =
    v4_store.CommitRequest(
      ..rep_g_u,
      author_signature: sign_commit(bob.sign_sk, vid, rep_g_u),
    )
  let assert Error(v4_store.RollbackDetected) =
    v4_store.commit_vault(storage, vid, "bob", rep_g_s)

  // P2 #6: structural completeness on head, committed pages, and out-of-range seq.
  let head_json_str =
    bit_array.to_string(v4_store.encode_head(h_after)) |> result.unwrap("")
  let empty_b = case bucket == 0 {
    True -> 1
    False -> 0
  }
  let assert Error(v4_store.InvalidInput("invalid_head")) =
    v4_store.decode_head(
      bit_array.from_string(string.replace(
        head_json_str,
        "\"ver_shard_hashes\"",
        "\"dropped_shards\"",
      )),
    )
  let assert Error(v4_store.InvalidInput("invalid_head")) =
    v4_store.decode_head(
      bit_array.from_string(string.replace(
        head_json_str,
        "\"" <> int.to_string(empty_b) <> "\":null,",
        "",
      )),
    )
  let assert Error(v4_store.InvalidInput("invalid_head")) =
    v4_store.decode_head(
      bit_array.from_string(string.replace(
        head_json_str,
        "\"log_page_hashes\":{\"0\":",
        "\"log_page_hashes\":{\"9\":",
      )),
    )
  let corrupt_head_store =
    port.Storage(..storage, read_object: fn(path) {
      case path == v4_store.vault_head_path(vid) {
        True -> Ok(port.StoredObject(<<"not-json":utf8>>, "etag"))
        False -> storage.read_object(path)
      }
    })
  let assert Error(v4_store.StorageUnavailable) =
    v4_store.read_head(corrupt_head_store, vid)
  // Missing entry inside committed [1, seq] -> StorageUnavailable; seq > head.seq -> NotFound.
  let assert Error(v4_store.NotFound) =
    v4_store.read_log(storage, vid, h_after.seq + 1)
  let missing_entry_store =
    port.Storage(..storage, read_object: fn(path) {
      case string.contains(path, "/log/") {
        True -> Error(port.NotFound)
        False -> storage.read_object(path)
      }
    })
  let assert Error(v4_store.StorageUnavailable) =
    v4_store.read_log(missing_entry_store, vid, 1)

  // P3-N10: create_vault retry by removed creator -> Forbidden; failing read_manifest_at -> StorageUnavailable.
  let mp_fail_store =
    port.Storage(..storage, read_object: fn(path) {
      case string.contains(path, "/manifest-pages/") {
        True -> Error(port.ConnectionFailed("down"))
        False -> storage.read_object(path)
      }
    })
  let assert Error(v4_store.StorageUnavailable) =
    v4_store.create_vault(
      mp_fail_store,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      True,
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      storage,
      v4_afk_events.AfkEvent(
        3,
        Some("org_1"),
        "member.removed",
        Some("alice"),
        None,
        None,
      ),
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.create_vault(
      storage,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      True,
    )
  io.println("v4_round2_shard_overflow_and_head_completeness OK")
}

fn round2_monotonic_org_events_retries_and_races() {
  // Out-of-order replica seq=1 (active) after seq=2 (removed) does NOT regress membership,
  // both through process_event (cursor) and direct apply_org_member_event (second replica with stale cursor).
  let st_ooo = mem_storage()
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_ooo,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.removed",
        Some("bob"),
        None,
        None,
      ),
    )
  let assert Ok(v4_afk_events.SkippedStale) =
    v4_afk_events.process_event(
      st_ooo,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("bob"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(#(False, v4_store.OrgMemberState("removed", 2, []))) =
    v4_store.apply_org_member_event(st_ooo, "org_1", "bob", "active", 1)
  let assert Ok(False) = v4_store.is_org_member(st_ooo, "org_1", "bob")
  let assert Ok(Some(bob_state)) =
    v4_store.read_org_member(st_ooo, "org_1", "bob")
  let assert True =
    bob_state.last_event_seq == 2 && bob_state.status == "removed"

  // Stale retry after removal seq=2 + re-enroll seq=3 drops retry,
  // and create_vault rejects manifest carrying non-org member mallory!
  let st = mem_storage()
  let alice = make_actor("alice", "owner", 41)
  let bob = make_actor("bob", "member", 42)
  let mallory = make_actor("mallory", "member", 43)
  let nonce = string.repeat("c", 32)
  let vid = genesis_vid(nonce, Some("org_1"), alice)
  let m1 =
    build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      st,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let m1_bad =
    build_manifest_cbor(nonce, Some("org_1"), 1, 1, "alice", [alice, mallory], [
      #("alice", 1),
      #("mallory", 1),
    ])
  let bad_vid =
    string.slice(
      v4_afk_auth.sha256_hex(
        build_manifest_cbor(
          nonce,
          Some("org_1"),
          1,
          1,
          "alice",
          [alice, mallory],
          [],
        ),
      ),
      0,
      32,
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.create_vault(
      st,
      "alice",
      bad_vid,
      nonce,
      m1_bad,
      sign_manifest(alice.sign_sk, m1_bad),
      True,
    )

  let assert Ok(#(h0, _)) =
    v4_store.create_vault(
      st,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      True,
    )
  let flaky_rm =
    port.Storage(..st, read_object: fn(path) {
      case path == v4_store.vault_head_path(vid) {
        True -> Error(port.ConnectionFailed("down"))
        False -> st.read_object(path)
      }
    })
  // Removal at seq=2 queues retry entry (vid, alice, seq=2).
  let assert Ok(_) =
    v4_afk_events.process_event_at(
      flaky_rm,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.removed",
        Some("alice"),
        None,
        None,
      ),
      1000,
    )
  let assert Ok([r_entry]) = v4_afk_events.read_retry_entries(st)
  let assert True = r_entry.event_seq == 2
  // Alice re-enrolls at seq=3 -> stale retry at seq=2 must drop without freezing vault!
  let assert Ok(_) =
    v4_afk_events.process_event_at(
      st,
      v4_afk_events.AfkEvent(
        3,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
      1001,
    )
  let assert Ok(#(1, [])) = v4_afk_events.process_retry_vaults(st, 1005)
  let assert Ok([]) = v4_afk_events.read_retry_entries(st)
  let assert Ok(#(still_ok, _)) = v4_store.read_head(st, vid)
  let assert True =
    !still_ok.rekey_pending && list.length(still_ok.members) == 1

  // AutoJoin vs member.removed race: Bob leaves right after begin_org_join_intent writes pending_vaults
  // -> member.removed fences head via pending_vaults and AutoJoin loses head CAS!
  let assert Ok(_) =
    v4_afk_events.process_event(
      st,
      v4_afk_events.AfkEvent(
        4,
        Some("org_1"),
        "member.enrolled",
        Some("bob"),
        None,
        Some("active"),
      ),
    )
  let bob_org_path = v4_store.org_member_path("org_1", "bob")
  let join_once = process.new_subject()
  process.send(join_once, True)
  let join_race_st =
    port.Storage(..st, put_if_match: fn(path, etag, bytes) {
      let res = st.put_if_match(path, etag, bytes)
      case path == bob_org_path, res {
        True, Ok(_) ->
          case process.receive(join_once, 0) {
            Ok(True) -> {
              process.send(join_once, False)
              let assert Ok(_) =
                v4_afk_events.process_event(
                  st,
                  v4_afk_events.AfkEvent(
                    5,
                    Some("org_1"),
                    "member.removed",
                    Some("bob"),
                    None,
                    None,
                  ),
                )
              Nil
            }
            _ -> Nil
          }
        _, _ -> Nil
      }
      res
    })
  let m2_bob =
    build_manifest_cbor(nonce, Some("org_1"), 2, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let assert Error(v4_store.VersionConflict("cas_conflict")) =
    v4_store.update_manifest(
      join_race_st,
      vid,
      "alice",
      h0.manifest_rev,
      sign_manifest(alice.sign_sk, m2_bob),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2_bob), m2_bob, None),
    )
  let assert Ok(False) = v4_store.is_org_member(st, "org_1", "bob")
  let assert Ok(#(after_race, _)) = v4_store.read_head(st, vid)
  let assert True = list.length(after_race.members) == 1

  // Directory filters out pending_removals from members and lists them in pending_removals.
  let assert Ok(_) =
    v4_afk_events.process_event(
      st,
      v4_afk_events.AfkEvent(
        6,
        Some("org_1"),
        "member.enrolled",
        Some("bob"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(#(h_with_bob, _, False, [])) =
    v4_store.update_manifest(
      st,
      vid,
      "alice",
      after_race.manifest_rev,
      sign_manifest(alice.sign_sk, m2_bob),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2_bob), m2_bob, None),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      st,
      v4_afk_events.AfkEvent(
        7,
        Some("org_1"),
        "member.removed",
        Some("bob"),
        None,
        None,
      ),
    )
  let assert Ok(dir_after_rm) = v4_store.read_vault_directory(st, vid)
  let assert True =
    list.map(dir_after_rm.members, fn(m) { m.sub }) == ["alice"]
    && dir_after_rm.pending_removals == ["bob"]
    && h_with_bob.manifest_rev == 2

  // Concurrent newer retry seq=5 survives completion of older retry seq=1.
  let st_q = mem_storage()
  let q_alice = make_actor("alice", "owner", 61)
  let q_nonce = string.repeat("d", 32)
  let q_vid = genesis_vid(q_nonce, Some("org_1"), q_alice)
  let q_m1 =
    build_manifest_cbor(q_nonce, Some("org_1"), 1, 1, "alice", [q_alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_q,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_store.create_vault(
      st_q,
      "alice",
      q_vid,
      q_nonce,
      q_m1,
      sign_manifest(q_alice.sign_sk, q_m1),
      True,
    )
  let q_flaky =
    port.Storage(..st_q, read_object: fn(path) {
      case path == v4_store.vault_head_path(q_vid) {
        True -> Error(port.ConnectionFailed("down"))
        False -> st_q.read_object(path)
      }
    })
  let assert Ok(_) =
    v4_afk_events.process_event_at(
      q_flaky,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.removed",
        Some("alice"),
        None,
        None,
      ),
      1000,
    )
  // Re-trigger race while draining seq=2: queue seq=5 before CAS write on retry_vaults.
  let inject_newer =
    after_read_hook(st_q, "v4/afk_events/retry_vaults", 2, fn() {
      let assert Ok(_) =
        v4_afk_events.process_event_at(
          q_flaky,
          v4_afk_events.AfkEvent(
            5,
            Some("org_1"),
            "member.removed",
            Some("alice"),
            None,
            None,
          ),
          1000,
        )
      Nil
    })
  let assert Ok(#(1, _)) =
    v4_afk_events.process_retry_vaults(inject_newer, 1005)
  let assert Ok(rem_entries) = v4_afk_events.read_retry_entries(st_q)
  let assert True = list.any(rem_entries, fn(e) { e.event_seq == 5 })

  // create_vault vs member.removed race: Alice leaves right after org_vaults_path read -> create reconciles!
  let st_cr = mem_storage()
  let cr_nonce = string.repeat("e", 32)
  let cr_vid = genesis_vid(cr_nonce, Some("org_1"), alice)
  let cr_m1 =
    build_manifest_cbor(cr_nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_cr,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let cr_race_st =
    after_read_hook(st_cr, v4_store.org_vaults_path("org_1"), 1, fn() {
      let assert Ok(_) =
        v4_afk_events.process_event(
          st_cr,
          v4_afk_events.AfkEvent(
            2,
            Some("org_1"),
            "member.removed",
            Some("alice"),
            None,
            None,
          ),
        )
      Nil
    })
  let assert Ok(#(cr_h, _)) =
    v4_store.create_vault(
      cr_race_st,
      "alice",
      cr_vid,
      cr_nonce,
      cr_m1,
      sign_manifest(alice.sign_sk, cr_m1),
      True,
    )
  let assert True =
    cr_h.rekey_pending
    && cr_h.members == []
    && cr_h.pending_removals == ["alice"]
  let cr_rec =
    v4_store.CommitRecord(cr_vid, 1, "i1", "pw", 1, 0, repeat_byte(12, 1), <<
      "x":utf8,
    >>)
  let cr_cu =
    v4_store.CommitRequest(1, 1, 1, cr_h.manifest_hash, "alice", [cr_rec], <<>>)
  let cr_cs =
    v4_store.CommitRequest(
      ..cr_cu,
      author_signature: sign_commit(alice.sign_sk, cr_vid, cr_cu),
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.commit_vault(st_cr, cr_vid, "alice", cr_cs)
  io.println("v4_round2_monotonic_org_events_retries_and_races OK")
}

fn round3_intent_isolation_unknown_and_edge_hardening() {
  let alice = make_actor("alice", "owner", 71)
  let bob = make_actor("bob", "member", 72)

  // P1-1: lagging replica member.removed with lower seq must NOT evict re-enrolled member
  // or clear pending_vaults belonging to a newer seq=3 AutoJoin intent.
  let st_lag = mem_storage()
  let lag_nonce = string.repeat("1", 32)
  let lag_vid = genesis_vid(lag_nonce, Some("org_1"), alice)
  let lag_m1 =
    build_manifest_cbor(lag_nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_lag,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_lag,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.removed",
        Some("alice"),
        None,
        None,
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_lag,
      v4_afk_events.AfkEvent(
        3,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(#(lag_h0, _)) =
    v4_store.create_vault(
      st_lag,
      "alice",
      lag_vid,
      lag_nonce,
      lag_m1,
      sign_manifest(alice.sign_sk, lag_m1),
      True,
    )
  let assert Ok(#(_, bob_intent)) = {
    let assert Ok(_) =
      v4_afk_events.process_event(
        st_lag,
        v4_afk_events.AfkEvent(
          4,
          Some("org_1"),
          "member.enrolled",
          Some("bob"),
          None,
          Some("active"),
        ),
      )
    v4_store.begin_org_join_intent(st_lag, "org_1", "bob", lag_vid)
  }
  // Simulate a lagging replica with cursor=0 sharing org_member/vault state.
  let assert Ok(_) = st_lag.delete("v4/afk_events/cursor")
  let assert Ok(v4_afk_events.Processed(0, 0, [])) =
    v4_afk_events.process_event(
      st_lag,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.removed",
        Some("alice"),
        None,
        None,
      ),
    )
  let assert Ok(#(still_alice, _)) = v4_store.read_head(st_lag, lag_vid)
  let assert True =
    !still_alice.rekey_pending
    && list.length(still_alice.members) == 1
    && lag_h0.manifest_rev == 1
  let assert Ok(_) = st_lag.delete("v4/afk_events/cursor")
  let assert Ok(v4_afk_events.Processed(0, 0, [])) =
    v4_afk_events.process_event(
      st_lag,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.removed",
        Some("bob"),
        None,
        None,
      ),
    )
  let assert Ok(Some(bob_after_lag)) =
    v4_store.read_org_member(st_lag, "org_1", "bob")
  let assert True =
    bob_after_lag.status == "active"
    && list.contains(bob_after_lag.pending_vaults, bob_intent)

  // P1-2: sibling AutoJoin intents carry unique intent_ids; clearing intent 1 keeps intent 2 protected,
  // and member.removed clears only observed intents (leaving a newly added intent 3 intact).
  let st_sib = mem_storage()
  let sib_nonce = string.repeat("2", 32)
  let sib_vid = genesis_vid(sib_nonce, Some("org_1"), alice)
  let sib_m1 =
    build_manifest_cbor(sib_nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_sib,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_sib,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.enrolled",
        Some("bob"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_store.create_vault(
      st_sib,
      "alice",
      sib_vid,
      sib_nonce,
      sib_m1,
      sign_manifest(alice.sign_sk, sib_m1),
      True,
    )
  let assert Ok(#(_, ie1)) =
    v4_store.begin_org_join_intent(st_sib, "org_1", "bob", sib_vid)
  let assert Ok(#(_, ie2)) =
    v4_store.begin_org_join_intent(st_sib, "org_1", "bob", sib_vid)
  let assert True = ie1 != ie2
  let assert Ok(_) =
    v4_store.finish_org_join_intent(st_sib, "org_1", "bob", ie1)
  let assert Ok(Some(bob_mid)) =
    v4_store.read_org_member(st_sib, "org_1", "bob")
  let assert True =
    !list.contains(bob_mid.pending_vaults, ie1)
    && list.contains(bob_mid.pending_vaults, ie2)
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_sib,
      v4_afk_events.AfkEvent(
        3,
        Some("org_1"),
        "member.removed",
        Some("bob"),
        None,
        None,
      ),
    )
  let assert Ok(#(fenced_sib, _)) = v4_store.read_head(st_sib, sib_vid)
  let assert True =
    dict.get(fenced_sib.member_event_seqs, "bob") == Ok(3)
    && !fenced_sib.rekey_pending
  let assert Ok(Some(bob_done)) =
    v4_store.read_org_member(st_sib, "org_1", "bob")
  let assert True = bob_done.pending_vaults == []

  // P1-3: OutcomeUnknown on create_vault and update_manifest MUST NOT blind-clear pending_vaults
  // when head is absent/unchanged; when read-back sees the write, it reconciles and returns Ok.
  let st_unk = mem_storage()
  let unk_nonce = string.repeat("3", 32)
  let unk_vid = genesis_vid(unk_nonce, Some("org_1"), alice)
  let unk_m1 =
    build_manifest_cbor(unk_nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_unk,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let create_unk_absent =
    port.Storage(..st_unk, put_if_none_match: fn(path, bytes) {
      case path == v4_store.vault_head_path(unk_vid) {
        True -> Error(port.OutcomeUnknown("timeout"))
        False -> st_unk.put_if_none_match(path, bytes)
      }
    })
  let assert Error(v4_store.OutcomeUnknown) =
    v4_store.create_vault(
      create_unk_absent,
      "alice",
      unk_vid,
      unk_nonce,
      unk_m1,
      sign_manifest(alice.sign_sk, unk_m1),
      True,
    )
  let assert Ok(Some(a_kept)) =
    v4_store.read_org_member(st_unk, "org_1", "alice")
  let assert True =
    list.length(v4_store.pending_intents_for_vault(
      a_kept.pending_vaults,
      unk_vid,
    ))
    == 1
  // Late commit actually landed before OutcomeUnknown -> read-back reconciles and clears intent!
  let create_unk_landed =
    port.Storage(..st_unk, put_if_none_match: fn(path, bytes) {
      case path == v4_store.vault_head_path(unk_vid) {
        True -> {
          let _ = st_unk.put_if_none_match(path, bytes)
          Error(port.OutcomeUnknown("late_timeout"))
        }
        False -> st_unk.put_if_none_match(path, bytes)
      }
    })
  let assert Ok(#(unk_h0, _)) =
    v4_store.create_vault(
      create_unk_landed,
      "alice",
      unk_vid,
      unk_nonce,
      unk_m1,
      sign_manifest(alice.sign_sk, unk_m1),
      True,
    )
  let assert Ok(Some(a_cleared)) =
    v4_store.read_org_member(st_unk, "org_1", "alice")
  // Only the second call's intent_id is cleared; the first OutcomeUnknown intent remains isolated.
  let assert True = a_cleared.pending_vaults == a_kept.pending_vaults

  // update_manifest AutoJoin OutcomeUnknown when etag unchanged keeps intent; when landed reconciles.
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_unk,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.enrolled",
        Some("bob"),
        None,
        Some("active"),
      ),
    )
  let unk_m2 =
    build_manifest_cbor(unk_nonce, Some("org_1"), 2, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let upd_unk_absent =
    port.Storage(..st_unk, put_if_match: fn(path, etag, bytes) {
      case path == v4_store.vault_head_path(unk_vid) {
        True -> Error(port.OutcomeUnknown("timeout"))
        False -> st_unk.put_if_match(path, etag, bytes)
      }
    })
  let assert Error(v4_store.OutcomeUnknown) =
    v4_store.update_manifest(
      upd_unk_absent,
      unk_vid,
      "alice",
      unk_h0.manifest_rev,
      sign_manifest(alice.sign_sk, unk_m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(unk_m2), unk_m2, None),
    )
  let assert Ok(Some(b_kept)) = v4_store.read_org_member(st_unk, "org_1", "bob")
  let assert True =
    list.length(v4_store.pending_intents_for_vault(
      b_kept.pending_vaults,
      unk_vid,
    ))
    == 1
  let upd_unk_landed =
    port.Storage(..st_unk, put_if_match: fn(path, etag, bytes) {
      case path == v4_store.vault_head_path(unk_vid) {
        True -> {
          let _ = st_unk.put_if_match(path, etag, bytes)
          Error(port.OutcomeUnknown("late_timeout"))
        }
        False -> st_unk.put_if_match(path, etag, bytes)
      }
    })
  let assert Ok(#(unk_h1, _, False, [])) =
    v4_store.update_manifest(
      upd_unk_landed,
      unk_vid,
      "alice",
      unk_h0.manifest_rev,
      sign_manifest(alice.sign_sk, unk_m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(unk_m2), unk_m2, None),
    )
  let assert True = unk_h1.manifest_rev == 2
  let assert Ok(Some(b_cleared)) =
    v4_store.read_org_member(st_unk, "org_1", "bob")
  let assert True = b_cleared.pending_vaults == b_kept.pending_vaults

  // P2-1: create_vault staging failure after begin_org_intents_all clears its intent_id.
  let st_fail = mem_storage()
  let fail_nonce = string.repeat("4", 32)
  let fail_vid = genesis_vid(fail_nonce, Some("org_1"), alice)
  let fail_m1 =
    build_manifest_cbor(fail_nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_fail,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let fail_stage =
    port.Storage(..st_fail, put_if_none_match: fn(path, bytes) {
      case string.contains(path, "/manifests/") {
        True -> Error(port.ConnectionFailed("down"))
        False -> st_fail.put_if_none_match(path, bytes)
      }
    })
  let assert Error(v4_store.StorageUnavailable) =
    v4_store.create_vault(
      fail_stage,
      "alice",
      fail_vid,
      fail_nonce,
      fail_m1,
      sign_manifest(alice.sign_sk, fail_m1),
      True,
    )
  let assert Ok(Some(a_clean)) =
    v4_store.read_org_member(st_fail, "org_1", "alice")
  let assert True = a_clean.pending_vaults == []

  // P2-2: monotonic account_status + member.updated non-active/non-invited triggers vault removal.
  let st_p2 = mem_storage()
  let assert Ok(True) =
    v4_afk_auth.set_account_status_at(st_p2, "usr_s", v4_afk_auth.Suspended, 5)
  let assert Ok(False) =
    v4_afk_auth.set_account_status_at(st_p2, "usr_s", v4_afk_auth.Active, 4)
  let assert Ok(v4_afk_auth.Suspended) =
    v4_afk_auth.read_account_status(st_p2, "usr_s")
  let p2_nonce = string.repeat("5", 32)
  let p2_vid = genesis_vid(p2_nonce, Some("org_1"), alice)
  let p2_m1 =
    build_manifest_cbor(p2_nonce, Some("org_1"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) =
    v4_afk_events.process_event(
      st_p2,
      v4_afk_events.AfkEvent(
        1,
        Some("org_1"),
        "member.enrolled",
        Some("alice"),
        None,
        Some("active"),
      ),
    )
  let assert Ok(_) =
    v4_store.create_vault(
      st_p2,
      "alice",
      p2_vid,
      p2_nonce,
      p2_m1,
      sign_manifest(alice.sign_sk, p2_m1),
      True,
    )
  let assert Ok(v4_afk_events.Processed(0, 1, [disc_vid])) =
    v4_afk_events.process_event(
      st_p2,
      v4_afk_events.AfkEvent(
        2,
        Some("org_1"),
        "member.updated",
        Some("alice"),
        None,
        Some("deactivated"),
      ),
    )
  let assert True = disc_vid == p2_vid
  let assert Ok(#(p2_after, _)) = v4_store.read_head(st_p2, p2_vid)
  let assert True = p2_after.rekey_pending && p2_after.members == []

  // P2-3: verify_session_bearer_at checks revoked_before for afk_sid == None sessions.
  let st_sid = mem_storage()
  let assert Ok(#(pk, sk)) = v4_afk_auth.mldsa87_generate_key()
  let assert Ok(jwks) =
    v4_afk_auth.parse_jwks(
      "{\"keys\":[{\"kty\":\"AKP\",\"alg\":\"ML-DSA-87\",\"kid\":\"k1\",\"pub\":\""
      <> v4_afk_auth.b64url_encode(pk)
      <> "\"}]}",
    )
  let cfg =
    v4_afk_auth.AuthConfig(
      "https://auth.afk.surf",
      "https://sync.droppass.ai",
      jwks,
    )
  let sl_tok =
    sign_jwt(
      "{\"alg\":\"ML-DSA-87\",\"typ\":\"afk-identity+jwt\",\"kid\":\"k1\"}",
      "{\"iss\":\"https://auth.afk.surf\",\"aud\":\"https://sync.droppass.ai\",\"sub\":\"usr_race\",\"jti\":\"j_r3\",\"iat\":1000,\"exp\":2000}",
      sk,
    )
  let assert Ok(#(sl_b, _)) =
    v4_afk_auth.exchange_afk_token(st_sid, cfg, sl_tok, "dev_r3", 1005)
  // Advance revoked_before directly (without mutating session.revoked) to simulate concurrent exchange.
  let assert Ok(_) = v4_afk_auth.mark_revoked_before(st_sid, "usr_race", 1010)
  let assert Error(v4_afk_auth.RevokedSession) =
    v4_afk_auth.verify_session_bearer_at(st_sid, sl_b, 1015)

  // P2-4: feed_sse_bytes buffers raw bytes across a split 3-byte UTF-8 character ("中" = E4 B8 AD).
  let full_frame = <<
    "data: {\"seq\":9,\"org_id\":\"o1\",\"event_type\":\"member.updated\",\"payload_json\":{\"sub\":\"u_中\"}}\n\n":utf8,
  >>
  let prefix = <<
    "data: {\"seq\":9,\"org_id\":\"o1\",\"event_type\":\"member.updated\",\"payload_json\":{\"sub\":\"u_":utf8,
  >>
  let split_pos = bit_array.byte_size(prefix) + 1
  let assert Ok(chunk1) = bit_array.slice(full_frame, 0, split_pos)
  let assert Ok(chunk2) =
    bit_array.slice(
      full_frame,
      split_pos,
      bit_array.byte_size(full_frame) - split_pos,
    )
  let assert Ok(#([], sp1)) =
    v4_afk_events.feed_sse_bytes(v4_afk_events.new_sse_parser(), chunk1)
  let assert Ok(#([utf8_evt], _)) = v4_afk_events.feed_sse_bytes(sp1, chunk2)
  let assert True = utf8_evt.seq == 9 && utf8_evt.sub == Some("u_中")

  // P3: canonical int map keys reject "00" / "+0" / "01"; read_vault_blob returns 503 on digest mismatch.
  let h_json =
    bit_array.to_string(v4_store.encode_head(unk_h1)) |> result.unwrap("")
  let assert Error(v4_store.InvalidInput("invalid_head")) =
    v4_store.decode_head(
      bit_array.from_string(string.replace(
        h_json,
        "\"0\":null,",
        "\"00\":null,",
      )),
    )
  let assert Error(v4_store.InvalidInput("invalid_head")) =
    v4_store.decode_head(
      bit_array.from_string(string.replace(
        h_json,
        "\"log_page_hashes\":{\"0\":",
        "\"log_page_hashes\":{\"00\":",
      )),
    )
  let blob_digest = v4_afk_auth.sha256_hex(<<"expected-bytes":utf8>>)
  let assert Ok(_) =
    st_unk.put_if_none_match(v4_store.vault_blob_path(unk_vid, blob_digest), <<
      "tampered-bytes":utf8,
    >>)
  let blob_resp = v4_http.read_vault_blob(st_unk, unk_vid, "alice", blob_digest)
  let assert True =
    blob_resp.status == 503
    && response.get_header(blob_resp, "retry-after") == Ok("1")
  io.println("v4_round3_intent_isolation_unknown_and_edge_hardening OK")
}

fn pre_enablement_hardening_regressions() {
  let storage = mem_storage()
  let alice = make_actor("alice", "owner", 81)
  let bob = make_actor("bob", "member", 82)
  let carol = make_actor("carol", "member", 83)
  let nonce = string.repeat("d", 32)
  let vid = genesis_vid(nonce, Some("org_h"), alice)
  let m1 =
    build_manifest_cbor(nonce, Some("org_h"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(_) = v4_store.add_org_member(storage, "org_h", "alice")
  let assert Ok(_) = v4_store.add_org_member(storage, "org_h", "bob")
  let assert Ok(_) = v4_store.add_org_member(storage, "org_h", "carol")

  // Reject legacy 7-column member row and key_version=0.
  let legacy_7col =
    bit_array.concat([
      cbor_head(4, 9),
      cbor_head(0, 4),
      cbor_text("droppass/p4-manifest/v4"),
      cbor_text(nonce),
      cbor_text("org_h"),
      cbor_head(0, 1),
      cbor_head(0, 1),
      cbor_text("alice"),
      cbor_head(4, 1),
      cbor_head(4, 7),
      cbor_text("alice"),
      cbor_text("owner"),
      cbor_bytes(alice.enc_pk),
      cbor_bytes(alice.sign_pk),
      cbor_text(v4_afk_auth.sha256_hex(alice.enc_pk)),
      cbor_text(v4_afk_auth.sha256_hex(alice.sign_pk)),
      cbor_text(v4_afk_auth.sha256_hex(alice.rec_pk)),
      cbor_head(4, 1),
      cbor_head(4, 3),
      cbor_text("alice"),
      cbor_head(0, 1),
      hybrid_box_cbor(6),
    ])
  let assert Error(v4_store.InvalidInput("invalid_manifest_member")) =
    v4_store.decode_manifest_cbor(legacy_7col)
  let zero_kv =
    build_manifest_cbor(
      nonce,
      Some("org_h"),
      1,
      1,
      "alice",
      [TestActor(..alice, key_version: 0)],
      [#("alice", 1)],
    )
  let assert Error(v4_store.InvalidInput("invalid_manifest_member")) =
    v4_store.decode_manifest_cbor(zero_kv)

  // Keyset version archiving supports sequential catch-up chain reads.
  let rec_pub = valid_x25519_pub("1")
  let ks1 =
    make_endorsed_keyset(
      "usr_chain",
      1,
      bob.enc_pk,
      bob.sign_pk,
      bob.sign_sk,
      rec_pub,
      bob.rec_pk,
      Some(bob.rec_sk),
    )
  let assert Ok(ke1) = v4_store.create_keyset(storage, ks1)
  let assert Ok(ks1_body) = v4_store.decode_keyset_body(ks1.body_cbor)
  let ks2 =
    make_keyset_record(
      "usr_chain",
      2,
      bob.enc_pk,
      bob.sign_pk,
      bob.sign_sk,
      rec_pub,
      bob.rec_pk,
      ks1_body.recovery_endorsement,
      1,
      None,
    )
  let assert Ok(ke2) = v4_store.update_keyset(storage, ke1, ks2)
  let ks3 =
    make_keyset_record(
      "usr_chain",
      3,
      bob.enc_pk,
      bob.sign_pk,
      bob.sign_sk,
      rec_pub,
      bob.rec_pk,
      ks1_body.recovery_endorsement,
      1,
      None,
    )
  let assert Ok(_) = v4_store.update_keyset(storage, ke2, ks3)
  let assert Ok(chain) = v4_store.read_keyset_chain(storage, "usr_chain", 1, 3)
  let assert True = list.map(chain, fn(k) { k.key_version }) == [1, 2, 3]
  let assert Error(v4_store.NotFound) =
    v4_store.read_keyset_version(storage, "usr_chain", 4)

  // Self-rotation cannot drop or mutate another member's wrapped epoch key, and plain member cannot raise floor.
  let assert Ok(#(h1, _)) =
    v4_store.create_vault(
      storage,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      True,
    )
  let m2_bob =
    build_manifest_cbor(nonce, Some("org_h"), 2, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let assert Ok(#(h1b, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h1.manifest_rev,
      sign_manifest(alice.sign_sk, m2_bob),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2_bob), m2_bob, None),
    )
  let m2 =
    build_manifest_cbor(
      nonce,
      Some("org_h"),
      3,
      1,
      "alice",
      [alice, bob, carol],
      [#("alice", 1), #("bob", 1), #("carol", 1)],
    )
  let assert Ok(#(h2, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h1b.manifest_rev,
      sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2, None),
    )
  let bob2 = TestActor(..make_actor("bob", "member", 84), key_version: 2)
  let bob_rot_body =
    v4_store.encode_recovery_endorsement_body(
      "bob",
      2,
      bob2.sign_pk,
      bob2.enc_pk,
      rec_pub,
      bob2.rec_pk,
    )
  let assert Ok(bob_rot_end) =
    v4_afk_auth.mldsa87_sign_domain(
      bob.rec_sk,
      <<"droppass/p4-recovery-endorse/v4":utf8>>,
      bob_rot_body,
    )
  let m3_drop_carol =
    build_manifest_cbor(
      nonce,
      Some("org_h"),
      4,
      2,
      "alice",
      [alice, bob2, carol],
      [#("alice", 1), #("alice", 2), #("bob", 2), #("carol", 2)],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "bob",
      h2.manifest_rev,
      sign_manifest(bob.sign_sk, m3_drop_carol),
      v4_store.RotateMemberKeys(
        "bob",
        2,
        rec_pub,
        Some(bob2.rec_pk),
        bob.rec_pk,
        bob_rot_end,
        2,
        v4_afk_auth.sha256_hex(m3_drop_carol),
        m3_drop_carol,
      ),
    )
  let m3_raise_floor =
    build_manifest_cbor(
      nonce,
      Some("org_h"),
      4,
      2,
      "alice",
      [alice, bob2, carol],
      [#("alice", 2), #("bob", 2), #("carol", 2)],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "bob",
      h2.manifest_rev,
      sign_manifest(bob.sign_sk, m3_raise_floor),
      v4_store.RotateMemberKeys(
        "bob",
        2,
        rec_pub,
        Some(bob2.rec_pk),
        bob.rec_pk,
        bob_rot_end,
        2,
        v4_afk_auth.sha256_hex(m3_raise_floor),
        m3_raise_floor,
      ),
    )
  // Mutating alice's epoch-1 wrapped box also returns Forbidden.
  let tampered_m3 =
    bit_array.concat([
      cbor_head(4, 9),
      cbor_head(0, 4),
      cbor_text("droppass/p4-manifest/v4"),
      cbor_text(nonce),
      cbor_text("org_h"),
      cbor_head(0, 4),
      cbor_head(0, 2),
      cbor_text("alice"),
      cbor_head(4, 3),
      ..list.append(
        list.map([alice, bob2, carol], fn(m) {
          bit_array.concat([
            cbor_head(4, 8),
            cbor_text(m.sub),
            cbor_text(m.role),
            cbor_bytes(m.enc_pk),
            cbor_bytes(m.sign_pk),
            cbor_text(v4_afk_auth.sha256_hex(m.enc_pk)),
            cbor_text(v4_afk_auth.sha256_hex(m.sign_pk)),
            cbor_text(v4_afk_auth.sha256_hex(m.rec_pk)),
            cbor_head(0, m.key_version),
          ])
        }),
        [
          cbor_head(4, 5),
          cbor_head(4, 3),
          cbor_text("alice"),
          cbor_head(0, 1),
          hybrid_box_cbor(99),
          cbor_head(4, 3),
          cbor_text("carol"),
          cbor_head(0, 1),
          hybrid_box_cbor(6),
          cbor_head(4, 3),
          cbor_text("alice"),
          cbor_head(0, 2),
          hybrid_box_cbor(7),
          cbor_head(4, 3),
          cbor_text("bob"),
          cbor_head(0, 2),
          hybrid_box_cbor(7),
          cbor_head(4, 3),
          cbor_text("carol"),
          cbor_head(0, 2),
          hybrid_box_cbor(7),
        ],
      )
    ])
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "bob",
      h2.manifest_rev,
      sign_manifest(bob.sign_sk, tampered_m3),
      v4_store.RotateMemberKeys(
        "bob",
        2,
        rec_pub,
        Some(bob2.rec_pk),
        bob.rec_pk,
        bob_rot_end,
        2,
        v4_afk_auth.sha256_hex(tampered_m3),
        tampered_m3,
      ),
    )

  // Remove bob, then bob rejoins with externally rotated keys (key_version=2) via endorsed AutoJoin!
  let m3_rm_bob =
    build_manifest_cbor(nonce, Some("org_h"), 4, 2, "alice", [alice, carol], [
      #("alice", 2),
      #("carol", 2),
    ])
  let assert Ok(#(h3, _, False, ["bob"])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h2.manifest_rev,
      sign_manifest(alice.sign_sk, m3_rm_bob),
      v4_store.RemoveMemberAndRekey(
        ["bob"],
        None,
        2,
        v4_afk_auth.sha256_hex(m3_rm_bob),
        m3_rm_bob,
      ),
    )
  let assert Ok([]) = v4_store.account_directory(storage, "bob")
  let assert 403 =
    v4_http.member_lease(storage, vid, http.Get, [], "bob", <<>>).status
  let assert 200 =
    v4_http.member_lease(storage, vid, http.Get, [], "alice", <<>>).status
  let assert True = h3.min_retained_epoch == 2
  // Regressing min_retained_epoch back to 1 is rejected with EpochStale.
  let m4_regress_floor =
    build_manifest_cbor(
      nonce,
      Some("org_h"),
      5,
      2,
      "alice",
      [alice, carol, bob],
      [#("alice", 1), #("alice", 2), #("carol", 2), #("bob", 2)],
    )
  let assert Error(v4_store.EpochStale) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h3.manifest_rev,
      sign_manifest(alice.sign_sk, m4_regress_floor),
      v4_store.AutoJoin(
        v4_afk_auth.sha256_hex(m4_regress_floor),
        m4_regress_floor,
        None,
      ),
    )
  // Rejoin bob with key_version=2 without proof -> PinnedKeyMismatch; with proof -> Ok and updates pin!
  let m4_rejoin =
    build_manifest_cbor(
      nonce,
      Some("org_h"),
      5,
      2,
      "alice",
      [alice, carol, bob2],
      [#("alice", 2), #("carol", 2), #("bob", 2)],
    )
  let assert Error(v4_store.PinnedKeyMismatch("bob")) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h3.manifest_rev,
      sign_manifest(alice.sign_sk, m4_rejoin),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m4_rejoin), m4_rejoin, None),
    )
  let rj_proof =
    v4_store.RotationProofRecord(
      "bob",
      2,
      rec_pub,
      bob2.rec_pk,
      bob.rec_pk,
      bob_rot_end,
    )
  let assert Ok(#(h4, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h3.manifest_rev,
      sign_manifest(alice.sign_sk, m4_rejoin),
      v4_store.AutoJoin(
        v4_afk_auth.sha256_hex(m4_rejoin),
        m4_rejoin,
        Some(rj_proof),
      ),
    )
  let assert True = dict.get(h4.member_key_versions, "bob") == Ok(2)
  // Rolling bob back to key_version=1 after removal fails with RollbackDetected.
  let m5_rm_bob =
    build_manifest_cbor(nonce, Some("org_h"), 6, 3, "alice", [alice, carol], [
      #("alice", 3),
      #("carol", 3),
    ])
  let assert Ok(#(h5, _, False, ["bob"])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h4.manifest_rev,
      sign_manifest(alice.sign_sk, m5_rm_bob),
      v4_store.RemoveMemberAndRekey(
        ["bob"],
        None,
        3,
        v4_afk_auth.sha256_hex(m5_rm_bob),
        m5_rm_bob,
      ),
    )
  let m6_rollback =
    build_manifest_cbor(
      nonce,
      Some("org_h"),
      7,
      3,
      "alice",
      [alice, carol, bob],
      [#("alice", 3), #("carol", 3), #("bob", 3)],
    )
  let assert Error(v4_store.RollbackDetected) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h5.manifest_rev,
      sign_manifest(alice.sign_sk, m6_rollback),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m6_rollback), m6_rollback, None),
    )

  // Measure pruned 127-member manifest across epochs (2 epochs retained) vs 4 MiB ceiling.
  let members_127 =
    list.map(int_range(1, 127), fn(i) {
      let role = case i == 1 {
        True -> "owner"
        False -> "member"
      }
      make_actor("orgm_" <> int.to_string(i), role, { i % 200 } + 1)
    })
  let pruned_keys_34_35 =
    list.flat_map(members_127, fn(m) { [#(m.sub, 34), #(m.sub, 35)] })
  let m_127_pruned =
    build_manifest_cbor(
      nonce,
      Some("org_h"),
      35,
      35,
      "orgm_1",
      members_127,
      pruned_keys_34_35,
    )
  let pruned_size = bit_array.byte_size(m_127_pruned)
  let assert Ok(decoded_127) = v4_store.decode_manifest_cbor(m_127_pruned)
  let assert True =
    list.length(decoded_127.members) == 127 && pruned_size < 1_048_576
  io.println(
    "v4_pre_enablement_hardening_regressions OK (127m_2epoch_manifest_bytes="
    <> int.to_string(pruned_size)
    <> ")",
  )
}

fn r2_hardening_regressions() -> Nil {
  let storage = mem_storage()
  let alice = make_actor("alice", "owner", 111)
  let bob = make_actor("bob", "owner", 112)
  let carol = make_actor("carol", "admin", 113)
  let dave = make_actor("dave", "member", 114)
  let eve = make_actor("eve", "member", 115)
  let nonce = "dddddddddddddddddddddddddddddddd"
  let vid = genesis_vid(nonce, Some("org_r2"), alice)
  let assert Ok(_) = v4_store.add_org_member(storage, "org_r2", "alice")
  let assert Ok(_) = v4_store.add_org_member(storage, "org_r2", "bob")
  let assert Ok(_) = v4_store.add_org_member(storage, "org_r2", "carol")
  let assert Ok(_) = v4_store.add_org_member(storage, "org_r2", "dave")
  let assert Ok(_) = v4_store.add_org_member(storage, "org_r2", "eve")
  let assert Ok(_) =
    v4_afk_auth.set_account_status(storage, "alice", v4_afk_auth.Active)
  let assert Ok(_) =
    v4_afk_auth.set_account_status(storage, "bob", v4_afk_auth.Active)
  let assert Ok(_) =
    v4_afk_auth.set_account_status(storage, "carol", v4_afk_auth.Active)

  let m1 =
    build_manifest_cbor(nonce, Some("org_r2"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(#(h1, _)) =
    v4_store.create_vault(
      storage,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      True,
    )
  let m2 =
    build_manifest_cbor(nonce, Some("org_r2"), 2, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let assert Ok(#(h2, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h1.manifest_rev,
      sign_manifest(alice.sign_sk, m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m2), m2, None),
    )
  let m3 =
    build_manifest_cbor(
      nonce,
      Some("org_r2"),
      3,
      1,
      "alice",
      [alice, bob, carol],
      [#("alice", 1), #("bob", 1), #("carol", 1)],
    )
  let assert Ok(#(h3, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h2.manifest_rev,
      sign_manifest(alice.sign_sk, m3),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m3), m3, None),
    )
  let m4 =
    build_manifest_cbor(
      nonce,
      Some("org_r2"),
      4,
      1,
      "alice",
      [alice, bob, carol, dave],
      [#("alice", 1), #("bob", 1), #("carol", 1), #("dave", 1)],
    )
  let assert Ok(#(h4, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h3.manifest_rev,
      sign_manifest(alice.sign_sk, m4),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(m4), m4, None),
    )

  // AutoJoin and RoleChange must preserve existing epoch_keys byte-for-byte.
  let m5_join_tamper =
    bit_array.concat([
      cbor_head(4, 9),
      cbor_head(0, 4),
      cbor_text("droppass/p4-manifest/v4"),
      cbor_text(nonce),
      cbor_text("org_r2"),
      cbor_head(0, 5),
      cbor_head(0, 1),
      cbor_text("alice"),
      cbor_head(4, 5),
      ..list.append(
        list.map([alice, bob, carol, dave, eve], fn(m) {
          bit_array.concat([
            cbor_head(4, 8),
            cbor_text(m.sub),
            cbor_text(m.role),
            cbor_bytes(m.enc_pk),
            cbor_bytes(m.sign_pk),
            cbor_text(v4_afk_auth.sha256_hex(m.enc_pk)),
            cbor_text(v4_afk_auth.sha256_hex(m.sign_pk)),
            cbor_text(v4_afk_auth.sha256_hex(m.rec_pk)),
            cbor_head(0, m.key_version),
          ])
        }),
        [
          cbor_head(4, 5),
          cbor_head(4, 3),
          cbor_text("alice"),
          cbor_head(0, 1),
          hybrid_box_cbor(77),
          cbor_head(4, 3),
          cbor_text("bob"),
          cbor_head(0, 1),
          hybrid_box_cbor(6),
          cbor_head(4, 3),
          cbor_text("carol"),
          cbor_head(0, 1),
          hybrid_box_cbor(6),
          cbor_head(4, 3),
          cbor_text("dave"),
          cbor_head(0, 1),
          hybrid_box_cbor(6),
          cbor_head(4, 3),
          cbor_text("eve"),
          cbor_head(0, 1),
          hybrid_box_cbor(6),
        ],
      )
    ])
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h4.manifest_rev,
      sign_manifest(alice.sign_sk, m5_join_tamper),
      v4_store.AutoJoin(
        v4_afk_auth.sha256_hex(m5_join_tamper),
        m5_join_tamper,
        None,
      ),
    )
  let dave_admin = TestActor(..dave, role: "admin")
  let m5_rc_tamper =
    bit_array.concat([
      cbor_head(4, 9),
      cbor_head(0, 4),
      cbor_text("droppass/p4-manifest/v4"),
      cbor_text(nonce),
      cbor_text("org_r2"),
      cbor_head(0, 5),
      cbor_head(0, 1),
      cbor_text("alice"),
      cbor_head(4, 4),
      ..list.append(
        list.map([alice, bob, carol, dave_admin], fn(m) {
          bit_array.concat([
            cbor_head(4, 8),
            cbor_text(m.sub),
            cbor_text(m.role),
            cbor_bytes(m.enc_pk),
            cbor_bytes(m.sign_pk),
            cbor_text(v4_afk_auth.sha256_hex(m.enc_pk)),
            cbor_text(v4_afk_auth.sha256_hex(m.sign_pk)),
            cbor_text(v4_afk_auth.sha256_hex(m.rec_pk)),
            cbor_head(0, m.key_version),
          ])
        }),
        [
          cbor_head(4, 4),
          cbor_head(4, 3),
          cbor_text("alice"),
          cbor_head(0, 1),
          hybrid_box_cbor(77),
          cbor_head(4, 3),
          cbor_text("bob"),
          cbor_head(0, 1),
          hybrid_box_cbor(6),
          cbor_head(4, 3),
          cbor_text("carol"),
          cbor_head(0, 1),
          hybrid_box_cbor(6),
          cbor_head(4, 3),
          cbor_text("dave"),
          cbor_head(0, 1),
          hybrid_box_cbor(6),
        ],
      )
    ])
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h4.manifest_rev,
      sign_manifest(alice.sign_sk, m5_rc_tamper),
      v4_store.RoleChange(
        "dave",
        "admin",
        v4_afk_auth.sha256_hex(m5_rc_tamper),
        m5_rc_tamper,
      ),
    )

  // Admin cannot raise min_retained_epoch on RemoveMemberAndRekey or RotateMemberKeys (checked with no live fields).
  let m5_adm_prune =
    build_manifest_cbor(
      nonce,
      Some("org_r2"),
      5,
      2,
      "alice",
      [alice, bob, carol],
      [#("alice", 2), #("bob", 2), #("carol", 2)],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      h4.manifest_rev,
      sign_manifest(carol.sign_sk, m5_adm_prune),
      v4_store.RemoveMemberAndRekey(
        ["dave"],
        None,
        2,
        v4_afk_auth.sha256_hex(m5_adm_prune),
        m5_adm_prune,
      ),
    )
  let rec_pub = valid_x25519_pub("5")
  let carol2 = TestActor(..make_actor("carol", "admin", 123), key_version: 2)
  let cr_body =
    v4_store.encode_recovery_endorsement_body(
      "carol",
      2,
      carol2.sign_pk,
      carol2.enc_pk,
      rec_pub,
      carol2.rec_pk,
    )
  let assert Ok(cr_end) =
    v4_afk_auth.mldsa87_sign_domain(
      carol.rec_sk,
      <<"droppass/p4-recovery-endorse/v4":utf8>>,
      cr_body,
    )
  let m5_adm_rot_prune =
    build_manifest_cbor(
      nonce,
      Some("org_r2"),
      5,
      2,
      "alice",
      [alice, bob, carol2, dave],
      [#("alice", 2), #("bob", 2), #("carol", 2), #("dave", 2)],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      h4.manifest_rev,
      sign_manifest(carol.sign_sk, m5_adm_rot_prune),
      v4_store.RotateMemberKeys(
        "carol",
        2,
        rec_pub,
        Some(carol2.rec_pk),
        carol.rec_pk,
        cr_end,
        2,
        v4_afk_auth.sha256_hex(m5_adm_rot_prune),
        m5_adm_rot_prune,
      ),
    )

  // Commit two fields at epoch 1 -> epoch_live_counts = {1: 2}.
  let r_a1 =
    v4_store.CommitRecord(vid, 1, "it_a", "pw", 1, 0, repeat_byte(12, 11), <<
      "live-a1":utf8,
    >>)
  let r_b1 =
    v4_store.CommitRecord(vid, 1, "it_b", "pw", 1, 0, repeat_byte(12, 12), <<
      "live-b1":utf8,
    >>)
  let c1_u =
    v4_store.CommitRequest(
      h4.seq + 1,
      1,
      h4.manifest_rev,
      h4.manifest_hash,
      "alice",
      [r_a1, r_b1],
      <<>>,
    )
  let c1 =
    v4_store.CommitRequest(
      ..c1_u,
      author_signature: sign_commit(alice.sign_sk, vid, c1_u),
    )
  let assert Ok(#(h4c, _)) = v4_store.commit_vault(storage, vid, "alice", c1)
  let assert True = dict.get(h4c.epoch_live_counts, 1) == Ok(2)

  // RemoveMemberAndRekey cannot drop surviving members' epoch-1 keys when floor stays 1.
  let m5_rm_drop_surv =
    build_manifest_cbor(
      nonce,
      Some("org_r2"),
      5,
      2,
      "alice",
      [alice, bob, carol],
      [#("alice", 1), #("alice", 2), #("bob", 2), #("carol", 2)],
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h4c.manifest_rev,
      sign_manifest(alice.sign_sk, m5_rm_drop_surv),
      v4_store.RemoveMemberAndRekey(
        ["dave"],
        None,
        2,
        v4_afk_auth.sha256_hex(m5_rm_drop_surv),
        m5_rm_drop_surv,
      ),
    )

  // Even Owner cannot prune past epoch 1 while epoch_live_counts[1] > 0.
  let assert Error(v4_store.EpochStale) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h4c.manifest_rev,
      sign_manifest(alice.sign_sk, m5_adm_prune),
      v4_store.RemoveMemberAndRekey(
        ["dave"],
        None,
        2,
        v4_afk_auth.sha256_hex(m5_adm_prune),
        m5_adm_prune,
      ),
    )

  // Keep epoch-1 keys while moving to epoch 2, then rewrite it_a and delete (tombstone) it_b at epoch 2.
  let m5_keep =
    build_manifest_cbor(
      nonce,
      Some("org_r2"),
      5,
      2,
      "alice",
      [alice, bob, carol],
      [
        #("alice", 1),
        #("bob", 1),
        #("carol", 1),
        #("alice", 2),
        #("bob", 2),
        #("carol", 2),
      ],
    )
  let assert Ok(#(h5, _, False, ["dave"])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h4c.manifest_rev,
      sign_manifest(alice.sign_sk, m5_keep),
      v4_store.RemoveMemberAndRekey(
        ["dave"],
        None,
        2,
        v4_afk_auth.sha256_hex(m5_keep),
        m5_keep,
      ),
    )
  let r_a2 =
    v4_store.CommitRecord(vid, 2, "it_a", "pw", 2, 1, repeat_byte(12, 21), <<
      "live-a2":utf8,
    >>)
  let c2_u =
    v4_store.CommitRequest(
      h5.seq + 1,
      2,
      h5.manifest_rev,
      h5.manifest_hash,
      "alice",
      [r_a2],
      <<>>,
    )
  let c2 =
    v4_store.CommitRequest(
      ..c2_u,
      author_signature: sign_commit(alice.sign_sk, vid, c2_u),
    )
  let assert Ok(#(h5c, _)) = v4_store.commit_vault(storage, vid, "alice", c2)
  let assert True =
    dict.get(h5c.epoch_live_counts, 1) == Ok(1)
    && dict.get(h5c.epoch_live_counts, 2) == Ok(1)
  // Still 1 field in epoch 1 -> Owner pruning to epoch 2 is rejected!
  let m6_prune_2 =
    build_manifest_cbor(nonce, Some("org_r2"), 6, 3, "alice", [alice, bob], [
      #("alice", 2),
      #("bob", 2),
      #("alice", 3),
      #("bob", 3),
    ])
  let assert Error(v4_store.EpochStale) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h5c.manifest_rev,
      sign_manifest(alice.sign_sk, m6_prune_2),
      v4_store.RemoveMemberAndRekey(
        ["carol"],
        None,
        3,
        v4_afk_auth.sha256_hex(m6_prune_2),
        m6_prune_2,
      ),
    )
  let r_b2 =
    v4_store.CommitRecord(vid, 2, "it_b", "pw", 2, 1, repeat_byte(12, 22), <<
      "tomb-b2":utf8,
    >>)
  let c3_u =
    v4_store.CommitRequest(
      h5c.seq + 1,
      2,
      h5c.manifest_rev,
      h5c.manifest_hash,
      "alice",
      [r_b2],
      <<>>,
    )
  let c3 =
    v4_store.CommitRequest(
      ..c3_u,
      author_signature: sign_commit(alice.sign_sk, vid, c3_u),
    )
  let assert Ok(#(h5c2, _)) = v4_store.commit_vault(storage, vid, "alice", c3)
  let assert True =
    dict.get(h5c2.epoch_live_counts, 1) == Error(Nil)
    && dict.get(h5c2.epoch_live_counts, 2) == Ok(2)
  // Co-owner departure via AFK ID fencing: bob is removed from head.members
  // while prev_manifest still lists bob as owner -> admin carol CANNOT remove bob!
  let assert Ok(True) =
    v4_store.mark_member_removed_for_rekey(storage, vid, "bob")
  let m6_rm_bob_prune =
    build_manifest_cbor(nonce, Some("org_r2"), 6, 3, "alice", [alice, carol], [
      #("alice", 2),
      #("carol", 2),
      #("alice", 3),
      #("carol", 3),
    ])
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid,
      "carol",
      h5c2.manifest_rev,
      sign_manifest(carol.sign_sk, m6_rm_bob_prune),
      v4_store.RemoveMemberAndRekey(
        ["bob"],
        None,
        3,
        v4_afk_auth.sha256_hex(m6_rm_bob_prune),
        m6_rm_bob_prune,
      ),
    )
  // Now alice (surviving owner) removes departed co-owner bob AND prunes epoch 1 -> Ok (min_retained_epoch=2)!
  let assert Ok(#(h6, _, False, ["bob"])) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h5c2.manifest_rev,
      sign_manifest(alice.sign_sk, m6_rm_bob_prune),
      v4_store.RemoveMemberAndRekey(
        ["bob"],
        None,
        3,
        v4_afk_auth.sha256_hex(m6_rm_bob_prune),
        m6_rm_bob_prune,
      ),
    )
  let assert True = h6.min_retained_epoch == 2
  // Also confirm epoch-3 pruning is still blocked while epoch_live_counts[2] == 2.
  let m7_prune_3 =
    build_manifest_cbor(nonce, Some("org_r2"), 7, 4, "alice", [alice, carol], [
      #("alice", 3),
      #("carol", 3),
      #("alice", 4),
      #("carol", 4),
    ])
  let assert Error(v4_store.EpochStale) =
    v4_store.update_manifest(
      storage,
      vid,
      "alice",
      h6.manifest_rev,
      sign_manifest(alice.sign_sk, m7_prune_3),
      v4_store.RemoveMemberAndRekey(
        ["carol"],
        None,
        4,
        v4_afk_auth.sha256_hex(m7_prune_3),
        m7_prune_3,
      ),
    )
  let _ = m6_prune_2

  // short_lived > 86400 rejected, and wildcard grant_scope "*" rejected.
  let dummy_rec =
    v4_approvals.ApprovalRecord(
      req_id: "r_ttl",
      vault_id: vid,
      caller_id: "cli1",
      source: "cli",
      grant_kind: "short_lived:86401",
      request_envelope: "AA",
      created_at: 1000,
      ttl_secs: 60,
      req_eph_pk_hash: string.repeat("a", 64),
      req_eph_pk_b64: "AA",
      eph_is_memory_only: True,
      caller_signature: "AA",
      caller_sign_pk: "",
      registered_by: "",
      registration_sig: "",
      status: v4_approvals.Pending,
    )
  let assert Error(v4_approvals.InvalidRequest("invalid_grant_kind")) =
    v4_approvals.encode_approval_request_sign_body(
      dummy_rec,
      <<"env":utf8>>,
      repeat_byte(1216, 1),
    )
  let assert Ok(_) =
    v4_approvals.encode_approval_request_sign_body(
      v4_approvals.ApprovalRecord(..dummy_rec, grant_kind: "short_lived:86400"),
      <<"env":utf8>>,
      repeat_byte(1216, 1),
    )
  // Wildcard "*" grant must NOT match a specific scope "read:tok".
  let app_storage = mem_storage()
  let assert Ok(_) = v4_store.add_org_member(app_storage, "org_r2", "alice")
  let assert Ok(_) =
    v4_afk_auth.set_account_status(app_storage, "alice", v4_afk_auth.Active)
  let assert Ok(#(ah1, _)) =
    v4_store.create_vault(
      app_storage,
      "alice",
      vid,
      nonce,
      m1,
      sign_manifest(alice.sign_sk, m1),
      True,
    )
  let #(cpk, csk) = case v4_afk_auth.mldsa87_generate_key() {
    Ok(p) -> p
    Error(_) -> panic
  }
  let disk_hash = v4_afk_auth.sha256_hex(<<"disk-pk":utf8>>)
  let reg_body =
    v4_approvals.encode_caller_reg_body(vid, "c_wild", disk_hash, cpk)
  let assert Ok(reg_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-caller-reg/v4":utf8>>,
      reg_body,
    )
  let assert Ok(#(_, ctok)) =
    v4_approvals.register_caller(
      app_storage,
      vid,
      "c_wild",
      disk_hash,
      cpk,
      reg_sig,
      "alice",
    )
  let g_body =
    v4_approvals.encode_plugin_grant_body(
      "g_wild",
      vid,
      "slack_bot",
      "*",
      "alice",
    )
  let assert Ok(g_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-plugin-grant/v4":utf8>>,
      g_body,
    )
  let assert Ok(_) =
    v4_approvals.create_plugin_grant(
      app_storage,
      v4_approvals.PluginGrant(
        "g_wild",
        vid,
        "slack_bot",
        "*",
        "alice",
        g_sig,
        False,
        1000,
      ),
    )
  let eph = repeat_byte(1216, 44)
  let w_req0 =
    v4_approvals.ApprovalRecord(
      req_id: "r_wild",
      vault_id: vid,
      caller_id: "c_wild",
      source: "cli",
      grant_kind: "plugin_standing:slack_bot:read:tok",
      request_envelope: v4_afk_auth.b64url_encode(<<"env":utf8>>),
      created_at: 1000,
      ttl_secs: 60,
      req_eph_pk_hash: v4_afk_auth.sha256_hex(eph),
      req_eph_pk_b64: v4_afk_auth.b64url_encode(eph),
      eph_is_memory_only: True,
      caller_signature: "",
      caller_sign_pk: "",
      registered_by: "",
      registration_sig: "",
      status: v4_approvals.Pending,
    )
  let assert Ok(ws_body) =
    v4_approvals.encode_approval_request_sign_body(w_req0, <<"env":utf8>>, eph)
  let assert Ok(ws_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      csk,
      <<"droppass/p4-approval-req/v4":utf8>>,
      ws_body,
    )
  let w_req =
    v4_approvals.ApprovalRecord(
      ..w_req0,
      caller_signature: v4_afk_auth.b64url_encode(ws_sig),
    )
  let assert Ok(_) =
    v4_approvals.submit_approval(
      app_storage,
      sync_events.Local,
      ctok,
      w_req,
      1005,
    )
  // Submitting a first-time plugin_standing request is allowed so the user can approve it,
  // but approving it with only a wildcard "*" grant must still fail with CallerUnauthorized.
  let wr_resp = <<"wild-resp":utf8>>
  let wr_body =
    v4_approvals.encode_approval_response_sign_body(
      "r_wild",
      vid,
      "approved",
      "alice",
      wr_resp,
    )
  let assert Ok(wr_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-approval-resp/v4":utf8>>,
      wr_body,
    )
  let assert Error(v4_approvals.CallerUnauthorized) =
    v4_approvals.decide_approval(
      app_storage,
      sync_events.Local,
      "r_wild",
      "approved",
      "alice",
      v4_afk_auth.b64url_encode(wr_resp),
      v4_afk_auth.b64url_encode(wr_sig),
      None,
      None,
      Some("g_wild"),
      1010,
    )
  let assert Error(v4_approvals.CallerUnauthorized) =
    v4_approvals.decide_approval(
      app_storage,
      sync_events.Local,
      "r_wild",
      "approved",
      "alice",
      v4_afk_auth.b64url_encode(wr_resp),
      v4_afk_auth.b64url_encode(wr_sig),
      None,
      None,
      None,
      1010,
    )
  // Creating a scoped grant and approving with its canonical grant_id succeeds and records it.
  let g_exact_body =
    v4_approvals.encode_plugin_grant_body(
      "g_exact",
      vid,
      "slack_bot",
      "read:tok",
      "alice",
    )
  let assert Ok(g_exact_sig) =
    v4_afk_auth.mldsa87_sign_domain(
      alice.sign_sk,
      <<"droppass/p4-plugin-grant/v4":utf8>>,
      g_exact_body,
    )
  let assert Ok(_) =
    v4_approvals.create_plugin_grant(
      app_storage,
      v4_approvals.PluginGrant(
        "g_exact",
        vid,
        "slack_bot",
        "read:tok",
        "alice",
        g_exact_sig,
        False,
        1010,
      ),
    )
  let assert Ok(wild_resolved) =
    v4_approvals.decide_approval(
      app_storage,
      sync_events.Local,
      "r_wild",
      "approved",
      "alice",
      v4_afk_auth.b64url_encode(wr_resp),
      v4_afk_auth.b64url_encode(wr_sig),
      None,
      None,
      Some("g_exact"),
      1011,
    )
  let assert v4_approvals.Resolved(_, _, _, _, _, _, Some("g_exact")) =
    wild_resolved.status
  let assert True =
    string.contains(
      json.to_string(v4_approvals.approval_json_at(wild_resolved, 1011)),
      "\"plugin_grant_id\":\"g_exact\"",
    )
  let assert Ok(_) =
    v4_approvals.revoke_plugin_grant(app_storage, vid, "g_exact")
  let assert Ok(revoked_g) =
    v4_approvals.read_plugin_grant(app_storage, vid, "g_exact")
  let assert True = revoked_g.revoked
  let assert Ok(["org_r2"]) = v4_store.account_org_ids(app_storage, "alice")
  let _ = ah1

  // Partial target_subs must not silently drop pending_removals entries
  // (neither a departed co-owner nor a departed plain member).
  let nonce2 = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"
  let vid2 = genesis_vid(nonce2, Some("org_r2"), alice)
  let pr_m1 =
    build_manifest_cbor(nonce2, Some("org_r2"), 1, 1, "alice", [alice], [
      #("alice", 1),
    ])
  let assert Ok(#(pr_h1, _)) =
    v4_store.create_vault(
      storage,
      "alice",
      vid2,
      nonce2,
      pr_m1,
      sign_manifest(alice.sign_sk, pr_m1),
      True,
    )
  let pr_m2 =
    build_manifest_cbor(nonce2, Some("org_r2"), 2, 1, "alice", [alice, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let assert Ok(#(pr_h2, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid2,
      "alice",
      pr_h1.manifest_rev,
      sign_manifest(alice.sign_sk, pr_m2),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(pr_m2), pr_m2, None),
    )
  let pr_m3 =
    build_manifest_cbor(
      nonce2,
      Some("org_r2"),
      3,
      1,
      "alice",
      [alice, bob, carol],
      [#("alice", 1), #("bob", 1), #("carol", 1)],
    )
  let assert Ok(#(pr_h3, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid2,
      "alice",
      pr_h2.manifest_rev,
      sign_manifest(alice.sign_sk, pr_m3),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(pr_m3), pr_m3, None),
    )
  let pr_m4 =
    build_manifest_cbor(
      nonce2,
      Some("org_r2"),
      4,
      1,
      "alice",
      [alice, bob, carol, dave],
      [#("alice", 1), #("bob", 1), #("carol", 1), #("dave", 1)],
    )
  let assert Ok(#(pr_h4, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid2,
      "alice",
      pr_h3.manifest_rev,
      sign_manifest(alice.sign_sk, pr_m4),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(pr_m4), pr_m4, None),
    )
  let pr_m5 =
    build_manifest_cbor(
      nonce2,
      Some("org_r2"),
      5,
      1,
      "alice",
      [alice, bob, carol, dave, eve],
      [#("alice", 1), #("bob", 1), #("carol", 1), #("dave", 1), #("eve", 1)],
    )
  let assert Ok(#(pr_h5, _, False, [])) =
    v4_store.update_manifest(
      storage,
      vid2,
      "alice",
      pr_h4.manifest_rev,
      sign_manifest(alice.sign_sk, pr_m5),
      v4_store.AutoJoin(v4_afk_auth.sha256_hex(pr_m5), pr_m5, None),
    )
  let assert Ok(True) =
    v4_store.mark_member_removed_for_rekey(storage, vid2, "bob")
  let pr_m6_drop =
    build_manifest_cbor(
      nonce2,
      Some("org_r2"),
      6,
      2,
      "alice",
      [alice, carol, eve],
      [
        #("alice", 1),
        #("carol", 1),
        #("eve", 1),
        #("alice", 2),
        #("carol", 2),
        #("eve", 2),
      ],
    )
  let assert Error(v4_store.InvalidInput("missing_pending_removal_targets")) =
    v4_store.update_manifest(
      storage,
      vid2,
      "carol",
      pr_h5.manifest_rev,
      sign_manifest(carol.sign_sk, pr_m6_drop),
      v4_store.RemoveMemberAndRekey(
        ["dave"],
        None,
        2,
        v4_afk_auth.sha256_hex(pr_m6_drop),
        pr_m6_drop,
      ),
    )
  let assert Error(v4_store.Forbidden) =
    v4_store.update_manifest(
      storage,
      vid2,
      "carol",
      pr_h5.manifest_rev,
      sign_manifest(carol.sign_sk, pr_m6_drop),
      v4_store.RemoveMemberAndRekey(
        ["bob", "dave"],
        None,
        2,
        v4_afk_auth.sha256_hex(pr_m6_drop),
        pr_m6_drop,
      ),
    )
  let pr_m6_owner =
    build_manifest_cbor(
      nonce2,
      Some("org_r2"),
      6,
      2,
      "alice",
      [alice, carol, dave, eve],
      [
        #("alice", 1),
        #("carol", 1),
        #("dave", 1),
        #("eve", 1),
        #("alice", 2),
        #("carol", 2),
        #("dave", 2),
        #("eve", 2),
      ],
    )
  let assert Ok(#(pr_h6, _, False, ["bob"])) =
    v4_store.update_manifest(
      storage,
      vid2,
      "alice",
      pr_h5.manifest_rev,
      sign_manifest(alice.sign_sk, pr_m6_owner),
      v4_store.RemoveMemberAndRekey(
        ["bob"],
        None,
        2,
        v4_afk_auth.sha256_hex(pr_m6_owner),
        pr_m6_owner,
      ),
    )
  let assert Ok(True) =
    v4_store.mark_member_removed_for_rekey(storage, vid2, "dave")
  let pr_m7 =
    build_manifest_cbor(nonce2, Some("org_r2"), 7, 3, "alice", [alice, carol], [
      #("alice", 1),
      #("carol", 1),
      #("alice", 2),
      #("carol", 2),
      #("alice", 3),
      #("carol", 3),
    ])
  let assert Error(v4_store.InvalidInput("missing_pending_removal_targets")) =
    v4_store.update_manifest(
      storage,
      vid2,
      "carol",
      pr_h6.manifest_rev,
      sign_manifest(carol.sign_sk, pr_m7),
      v4_store.RemoveMemberAndRekey(
        ["eve"],
        None,
        3,
        v4_afk_auth.sha256_hex(pr_m7),
        pr_m7,
      ),
    )
  let assert Ok(#(pr_h7, _, False, ["dave", "eve"])) =
    v4_store.update_manifest(
      storage,
      vid2,
      "carol",
      pr_h6.manifest_rev,
      sign_manifest(carol.sign_sk, pr_m7),
      v4_store.RemoveMemberAndRekey(
        ["dave", "eve"],
        None,
        3,
        v4_afk_auth.sha256_hex(pr_m7),
        pr_m7,
      ),
    )
  let assert True = pr_h7.pending_removals == [] && !pr_h7.rekey_pending

  io.println("v4_r2_hardening_regressions OK")
}

// Generate signed HTTP inputs without exporting the signing key.
pub fn main() {
  let a = make_actor("alice", "owner", 1)
  let n = string.repeat("1", 32)
  let id = genesis_vid(n, Some("org_1"), a)
  let m =
    build_manifest_cbor(n, Some("org_1"), 1, 1, "alice", [a], [#("alice", 1)])
  let bob = make_actor("bob", "admin", 2)
  let m2 =
    build_manifest_cbor(n, Some("org_1"), 2, 1, "alice", [a, bob], [
      #("alice", 1),
      #("bob", 1),
    ])
  let r =
    v4_store.CommitRecord(id, 1, "i1", "password", 1, 0, repeat_byte(12, 5), <<
      "ct":utf8,
    >>)
  let c =
    v4_store.CommitRequest(
      1,
      1,
      1,
      v4_afk_auth.sha256_hex(m),
      "alice",
      [r],
      <<>>,
    )
  let b = fn(bytes) { json.string(v4_afk_auth.b64url_encode(bytes)) }
  json.object([
    #(
      "update",
      json.object([
        #("kind", json.string("auto_join")),
        #("expected_manifest_rev", json.int(1)),
        #("manifest_hash", json.string(v4_afk_auth.sha256_hex(m2))),
        #("manifest_cbor", b(m2)),
        #("author_signature", b(sign_manifest(a.sign_sk, m2))),
      ]),
    ),
    #("id", json.string(id)),
    #(
      "create",
      json.object([
        #("generation", json.string(n)),
        #("manifest_cbor", b(m)),
        #("creator_signature", b(sign_manifest(a.sign_sk, m))),
      ]),
    ),
    #("signature", b(sign_commit(a.sign_sk, id, c))),
  ])
  |> json.to_string
  |> io.println
}
