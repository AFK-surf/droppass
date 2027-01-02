//// HTTP & WebSocket router for DropPass Profile 4 (`/v4/...`).

import droppass/v4_leases
import gleam/dict
import utc_time

import droppass/json_http.{type Response, empty, error, reply}
import droppass/sync_events.{type Bus}
import droppass/v4_afk_auth.{type AuthConfig}
import droppass/v4_approvals
import droppass/v4_store
import gleam/bit_array
import gleam/bytes_tree
import gleam/dynamic/decode
import gleam/erlang/process
import gleam/http.{Delete, Get, Post, Put}
import gleam/http/request.{type Request}
import gleam/http/response
import gleam/int
import gleam/json
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import mist
import open_loop/storage/port.{type Storage}

const v4_control_max_bytes = 262_144

const v4_manifest_stage_max_bytes = 4_194_304

const v4_commit_max_bytes = 2_097_152

const v4_blob_max_bytes = 16_777_216

const v4_read_chunk_bytes = 16_384

const v4_ws_auth_timeout_ms = 15_000

pub fn handle(
  req: Request(mist.Connection),
  storage: Storage,
  bus: Bus,
  auth: Result(AuthConfig, String),
  path: List(String),
) -> Response {
  case req.method, path {
    Post, ["auth", "afk-id"] ->
      case auth {
        Ok(cfg) -> auth_exchange(req, storage, cfg)
        Error(_) -> error(503, "v4_auth_unconfigured")
      }
    // Per-device session listing and revocation.
    Get, ["sessions"] ->
      with_session(req, storage, fn(session) {
        case
          v4_afk_auth.list_active_sessions(
            storage,
            session.sub,
            utc_time.now_seconds(),
          )
        {
          Ok(sessions) ->
            reply(
              200,
              json.object([
                #("sessions", json.array(sessions, v4_afk_auth.session_json)),
              ]),
            )
            |> response.set_header("cache-control", "no-store")
          Error(_) -> error(503, "storage_unavailable")
        }
      })
    Delete, ["sessions", token_hash] ->
      with_session(req, storage, fn(session) {
        case v4_afk_auth.revoke_own_session(storage, session.sub, token_hash) {
          Ok(True) -> empty(204)
          Ok(False) -> error(404, "not_found")
          Error(v4_afk_auth.InvalidToken) -> error(400, "invalid_session_hash")
          Error(_) -> error(503, "storage_unavailable")
        }
      })
    // AccountKeyset S3 CAS (signed + 24-word recovery endorsement).
    Get, ["accounts", sub, "keyset"] ->
      with_session(req, storage, fn(session) {
        case session.sub == sub {
          False -> error(403, "forbidden")
          True ->
            case v4_store.read_keyset(storage, sub) {
              Ok(#(ks, etag)) ->
                reply(200, v4_store.keyset_summary_json(ks))
                |> response.set_header("etag", etag)
                |> response.set_header("cache-control", "no-store")
              Error(e) -> store_error(e)
            }
        }
      })
    Get, ["accounts", sub, "keysets", ver_raw] ->
      with_session(req, storage, fn(session) {
        case session.sub == sub, int.parse(ver_raw) {
          False, _ -> error(403, "forbidden")
          True, Ok(ver) if ver >= 1 ->
            case v4_store.read_keyset_version(storage, sub, ver) {
              Ok(ks) ->
                reply(200, v4_store.keyset_summary_json(ks))
                |> response.set_header("cache-control", "no-store")
              Error(e) -> store_error(e)
            }
          True, _ -> error(400, "invalid_key_version")
        }
      })
    Put, ["accounts", sub, "keyset"] ->
      with_session(req, storage, fn(session) {
        case session.sub == sub {
          False -> error(403, "forbidden")
          True -> upsert_keyset(req, storage, sub)
        }
      })
    Get, ["vaults"] ->
      with_session(req, storage, fn(session) {
        case
          v4_store.account_directory(storage, session.sub),
          v4_store.active_org_ids_for_account(
            storage,
            session.sub,
            session.org_ids,
          )
        {
          Ok(rows), Ok(org_ids) ->
            reply(
              200,
              json.object([
                #("vaults", json.array(rows, fn(row) { row })),
                #("org_ids", json.array(org_ids, json.string)),
              ]),
            )
            |> response.set_header("cache-control", "no-store")
          Error(e), _ -> store_error(e)
          _, Error(e) -> store_error(e)
        }
      })
    Post, ["vaults", id, "leases", lid, "claim"] ->
      lease_request(req, storage, id, [lid, "claim"], None)
    _, ["vaults", id, "leases", ..parts] ->
      with_session(req, storage, fn(session) {
        lease_request(req, storage, id, parts, Some(session.sub))
      })
    // Vault Profile 4 routes.
    Put, ["vaults", vault_id] ->
      with_session(req, storage, fn(session) {
        create_vault(req, storage, vault_id, session.sub)
      })
    Get, ["vaults", vault_id, "head"] ->
      with_session(req, storage, fn(session) {
        case v4_store.read_head(storage, vault_id) {
          Error(e) -> store_error(e)
          Ok(#(head, etag)) ->
            case can_read_head(storage, head, session.sub) {
              False -> error(403, "forbidden")
              True ->
                reply(200, v4_store.head_json(head))
                |> response.set_header("etag", etag)
            }
        }
      })
    Post, ["vaults", vault_id, "commits"] ->
      with_session(req, storage, fn(session) {
        commit_vault(req, storage, bus, vault_id, session.sub)
      })
    Put, ["vaults", vault_id, "manifests", "stage"] ->
      with_session(req, storage, fn(session) {
        stage_vault_manifest(req, storage, vault_id, session.sub)
      })
    Put, ["vaults", vault_id, "manifest"] ->
      with_session(req, storage, fn(session) {
        update_manifest(req, storage, bus, vault_id, session.sub)
      })
    Get, ["vaults", vault_id, "members"] ->
      with_session(req, storage, fn(session) {
        read_vault_members(storage, vault_id, session.sub)
      })
    Get, ["vaults", vault_id, "callers", caller_id] ->
      with_session(req, storage, fn(session) {
        read_vault_caller(storage, vault_id, session.sub, caller_id)
      })
    Get, ["vaults", vault_id, "manifests", rev_raw] ->
      with_session(req, storage, fn(session) {
        read_vault_manifest(storage, vault_id, session.sub, rev_raw)
      })
    Get, ["vaults", vault_id, "blobs", digest] ->
      with_session(req, storage, fn(session) {
        read_vault_blob(storage, vault_id, session.sub, digest)
      })
    Put, ["vaults", vault_id, "blobs", digest] ->
      with_session(req, storage, fn(session) {
        put_vault_blob(req, storage, vault_id, session.sub, digest)
      })
    Get, ["vaults", vault_id, "log", seq_raw] ->
      with_session(req, storage, fn(session) {
        read_vault_log(storage, vault_id, session.sub, seq_raw)
      })
    Put, ["vaults", vault_id, "snapshots", snap_id] ->
      with_session(req, storage, fn(session) {
        put_vault_snapshot(req, storage, vault_id, session.sub, snap_id)
      })
    Get, ["vaults", vault_id, "snapshots", snap_id] ->
      with_session(req, storage, fn(session) {
        read_vault_snapshot(storage, vault_id, session.sub, snap_id)
      })
    // Q2: Owner/Admin-signed standing plugin grants.
    Post, ["vaults", vault_id, "plugin-grants"] ->
      with_session(req, storage, fn(session) {
        create_plugin_grant(req, storage, vault_id, session.sub)
      })
    Get, ["vaults", vault_id, "plugin-grants"] ->
      with_session(req, storage, fn(session) {
        list_plugin_grants(storage, vault_id, session.sub)
      })
    Get, ["vaults", vault_id, "plugin-grants", grant_id] ->
      with_session(req, storage, fn(session) {
        read_plugin_grant(storage, vault_id, session.sub, grant_id)
      })
    Delete, ["vaults", vault_id, "plugin-grants", grant_id] ->
      with_session(req, storage, fn(session) {
        revoke_plugin_grant(storage, vault_id, session.sub, grant_id)
      })
    // Vault-namespaced caller registration & revocation.
    Post, ["callers"] ->
      with_session(req, storage, fn(session) {
        register_caller(req, storage, session.sub)
      })
    Delete, ["vaults", vault_id, "callers", caller_id] ->
      with_session(req, storage, fn(session) {
        revoke_caller_http(storage, vault_id, session.sub, caller_id)
      })
    // Dual-end approval single-commit-point relay.
    Get, ["vaults", vault_id, "approvals"] ->
      with_session(req, storage, fn(session) {
        list_vault_approvals(storage, vault_id, session.sub)
      })
    Get, ["vaults", vault_id, "events"]
    | Get, ["vaults", vault_id, "approvals", "events"]
    -> approvals_websocket(req, bus, storage, vault_id)
    Put, ["approvals", req_id] -> submit_approval(req, storage, bus, req_id)
    Get, ["approvals", req_id] -> read_approval_http(req, storage, req_id)
    Put, ["approvals", req_id, "decision"] ->
      with_session(req, storage, fn(session) {
        decide_approval(req, storage, bus, req_id, session.sub)
      })
    Put, ["approvals", req_id, "blob", blob_ref] ->
      with_session(req, storage, fn(session) {
        put_approval_blob(req, storage, req_id, blob_ref, session.sub)
      })
    Get, ["approvals", req_id, "blob", blob_ref] ->
      get_approval_blob(req, storage, req_id, blob_ref)
    _, _ -> error(404, "not_found")
  }
}

fn with_session(
  req: Request(mist.Connection),
  storage: Storage,
  next: fn(v4_afk_auth.Session) -> Response,
) -> Response {
  case v4_afk_auth.authorize_request(req, storage) {
    Ok(session) -> next(session)
    Error(v4_afk_auth.AccountBlocked) -> error(403, "account_blocked")
    Error(v4_afk_auth.ExpiredSession) -> error(401, "session_expired")
    Error(v4_afk_auth.RevokedSession) -> error(401, "session_revoked")
    Error(_) -> error(401, "unauthorized")
  }
}

fn extract_caller_token(req: Request(body)) -> Option(String) {
  case request.get_header(req, "x-caller-token") {
    Ok(t) if t != "" -> Some(t)
    _ ->
      case request.get_header(req, "authorization") {
        Ok("Bearer " <> t) if t != "" -> Some(t)
        _ -> None
      }
  }
}

// Returns 404 (not 403) when credentials do not match the approval's caller or vault
// so callers of other vaults cannot probe req_id existence.
fn authorize_approval_reader(
  req: Request(body),
  storage: Storage,
  rec: v4_approvals.ApprovalRecord,
) -> Result(Nil, Response) {
  case request.get_header(req, "x-caller-token") {
    Ok(tok) if tok != "" ->
      v4_approvals.verify_caller_token(
        storage,
        rec.vault_id,
        rec.caller_id,
        tok,
      )
      |> result.replace(Nil)
      |> result.replace_error(error(404, "not_found"))
    _ ->
      case request.get_header(req, "authorization") {
        Ok("Bearer " <> tok) if tok != "" ->
          case v4_afk_auth.verify_session_bearer(storage, tok) {
            Ok(session) ->
              case v4_store.read_head(storage, rec.vault_id) {
                Ok(#(head, _)) ->
                  case is_active_member(head, session.sub) {
                    True -> Ok(Nil)
                    False -> Error(error(404, "not_found"))
                  }
                Error(_) -> Error(error(404, "not_found"))
              }
            Error(_) ->
              v4_approvals.verify_caller_token(
                storage,
                rec.vault_id,
                rec.caller_id,
                tok,
              )
              |> result.replace(Nil)
              |> result.replace_error(error(404, "not_found"))
          }
        _ -> Error(error(401, "unauthorized"))
      }
  }
}

fn is_active_member(head: v4_store.VaultHead, sub: String) -> Bool {
  case v4_store.find_active_member(head, sub) {
    Ok(_) -> True
    Error(_) -> False
  }
}

fn can_read_head(
  storage: Storage,
  head: v4_store.VaultHead,
  sub: String,
) -> Bool {
  case is_active_member(head, sub) {
    True -> True
    False ->
      case
        list.is_empty(head.members),
        head.org_id,
        list.contains(head.pending_removals, sub)
      {
        True, Some(org_id), True ->
          v4_store.is_org_member(storage, org_id, sub) == Ok(True)
        _, _, _ -> False
      }
  }
}

fn auth_exchange(
  req: Request(mist.Connection),
  storage: Storage,
  auth: AuthConfig,
) -> Response {
  let decoder = {
    use token <- decode.field("token", decode.string)
    use device_id <- decode.field("device_id", decode.string)
    decode.success(#(token, device_id))
  }
  use read <- json_http.with_limited(req, v4_control_max_bytes, decoder)
  case read() {
    Error(reason) -> json_http.rejection(reason, "invalid_json")
    Ok(#(token, device_id)) ->
      case
        v4_afk_auth.exchange_afk_token(
          storage,
          auth,
          token,
          device_id,
          utc_time.now_seconds(),
        )
      {
        Ok(#(bearer, session)) ->
          case
            v4_store.active_org_ids_for_account(
              storage,
              session.sub,
              session.org_ids,
            )
          {
            Ok(org_ids) ->
              reply(
                201,
                json.object([
                  #("session_token", json.string(bearer)),
                  #("sub", json.string(session.sub)),
                  #("device_id", json.string(session.device_id)),
                  #("expires_at", json.int(session.expires_at)),
                  #("org_ids", json.array(org_ids, json.string)),
                ]),
              )
              |> response.set_header("cache-control", "no-store")
            Error(e) -> store_error(e)
          }
        Error(v4_afk_auth.AccountBlocked) -> error(403, "account_blocked")
        Error(v4_afk_auth.RevokedSession) -> error(401, "session_revoked")
        Error(v4_afk_auth.StorageFailure(_)) ->
          error(503, "storage_unavailable")
        Error(_) -> error(401, "invalid_afk_id_token")
      }
  }
}

fn upsert_keyset(
  req: Request(mist.Connection),
  storage: Storage,
  sub: String,
) -> Response {
  let decoder = {
    use key_version <- decode.field("key_version", decode.int)
    use user_sign_pk_b64 <- decode.field("user_sign_pk", decode.string)
    use recovery_pub <- decode.field("recovery_pub", decode.string)
    use body_cbor_b64 <- decode.field("body_cbor", decode.string)
    use device_public_keys <- decode.optional_field(
      "device_public_keys",
      dict.new(),
      decode.dict(decode.string, decode.string),
    )
    use sig_b64 <- decode.field("signature", decode.string)
    decode.success(#(
      key_version,
      user_sign_pk_b64,
      recovery_pub,
      body_cbor_b64,
      sig_b64,
      device_public_keys,
    ))
  }
  use read <- json_http.with_limited(req, v4_control_max_bytes, decoder)
  case read() {
    Error(reason) -> json_http.rejection(reason, "invalid_json")
    Ok(#(
      key_version,
      sign_b64,
      recovery_pub,
      body_b64,
      sig_b64,
      device_public_keys,
    )) ->
      case
        v4_afk_auth.b64url_decode(sign_b64),
        v4_afk_auth.b64url_decode(body_b64),
        v4_afk_auth.b64url_decode(sig_b64)
      {
        Ok(user_sign_pk), Ok(body_cbor), Ok(signature) -> {
          let ks =
            v4_store.KeysetRecord(
              sub:,
              key_version:,
              user_sign_pk:,
              recovery_pub:,
              body_cbor:,
              signature:,
              device_public_keys:,
            )
          case
            request.get_header(req, "if-none-match"),
            request.get_header(req, "if-match")
          {
            Ok("*"), _ ->
              case v4_store.create_keyset(storage, ks) {
                Ok(etag) ->
                  reply(201, v4_store.keyset_summary_json(ks))
                  |> response.set_header("etag", etag)
                  |> response.set_header("cache-control", "no-store")
                Error(v4_store.KeysetExists(winner)) ->
                  reply(
                    409,
                    json.object([
                      #("error", json.string("keyset_exists")),
                      #("winner", v4_store.keyset_summary_json(winner)),
                    ]),
                  )
                  |> response.set_header("cache-control", "no-store")
                Error(e) -> store_error(e)
              }
            _, Ok(etag) ->
              case v4_store.update_keyset(storage, etag, ks) {
                Ok(new_etag) ->
                  reply(200, v4_store.keyset_summary_json(ks))
                  |> response.set_header("etag", new_etag)
                  |> response.set_header("cache-control", "no-store")
                Error(e) -> store_error(e)
              }
            _, _ -> error(428, "precondition_required")
          }
        }
        _, _, _ -> error(400, "invalid_encoding")
      }
  }
}

fn create_vault(
  req: Request(mist.Connection),
  storage: Storage,
  vault_id: String,
  creator_sub: String,
) -> Response {
  let decoder = {
    use generation <- decode.field("generation", decode.string)
    use creator_sig_b64 <- decode.field("creator_signature", decode.string)
    use manifest_cbor_b64 <- decode.optional_field(
      "manifest_cbor",
      "",
      decode.string,
    )
    use staged_hash <- decode.optional_field(
      "staged_manifest_hash",
      "",
      decode.string,
    )
    decode.success(#(
      generation,
      creator_sig_b64,
      manifest_cbor_b64,
      staged_hash,
    ))
  }
  use read <- json_http.with_limited(req, v4_manifest_stage_max_bytes, decoder)
  case read() {
    Error(reason) -> json_http.rejection(reason, "invalid_json")
    Ok(#(generation, sig_b64, mcbor_b64, staged_hash)) ->
      case v4_afk_auth.b64url_decode(sig_b64) {
        Error(_) -> error(400, "invalid_signature_encoding")
        Ok(creator_sig) -> {
          let mcbor_res = case staged_hash, mcbor_b64 {
            h, _ if h != "" ->
              v4_store.read_staged_manifest(storage, vault_id, h)
            _, b if b != "" ->
              v4_afk_auth.b64url_decode(b)
              |> result.replace_error(v4_store.InvalidInput(
                "invalid_manifest_encoding",
              ))
            _, _ -> Error(v4_store.InvalidInput("missing_manifest"))
          }
          case mcbor_res {
            Error(e) -> store_error(e)
            Ok(mcbor) ->
              case
                v4_store.create_vault(
                  storage,
                  creator_sub,
                  vault_id,
                  generation,
                  mcbor,
                  creator_sig,
                  True,
                )
              {
                Ok(#(saved, etag)) ->
                  reply(201, v4_store.head_json(saved))
                  |> response.set_header("etag", etag)
                Error(e) -> store_error(e)
              }
          }
        }
      }
  }
}

fn commit_vault(
  req: Request(mist.Connection),
  storage: Storage,
  bus: Bus,
  vault_id: String,
  actor_sub: String,
) -> Response {
  let rec_dec = {
    use r_vault <- decode.field("vault_id", decode.string)
    use r_epoch <- decode.field("epoch", decode.int)
    use item_id <- decode.field("item_id", decode.string)
    use field_key <- decode.field("field_key", decode.string)
    use ver <- decode.field("ver", decode.int)
    use base_ver <- decode.field("base_ver", decode.int)
    use nonce_b64 <- decode.field("nonce", decode.string)
    use ct_b64 <- decode.field("ciphertext", decode.string)
    decode.success(#(
      r_vault,
      r_epoch,
      item_id,
      field_key,
      ver,
      base_ver,
      nonce_b64,
      ct_b64,
    ))
  }
  let decoder = {
    use seq <- decode.field("seq", decode.int)
    use epoch <- decode.field("epoch", decode.int)
    use manifest_rev <- decode.field("manifest_rev", decode.int)
    use manifest_hash <- decode.field("manifest_hash", decode.string)
    use author_sub <- decode.field("author_sub", decode.string)
    use records <- decode.field("records", decode.list(rec_dec))
    use sig_b64 <- decode.field("author_signature", decode.string)
    decode.success(#(
      seq,
      epoch,
      manifest_rev,
      manifest_hash,
      author_sub,
      records,
      sig_b64,
    ))
  }
  use read <- json_http.with_limited(req, v4_commit_max_bytes, decoder)
  case read() {
    Error(r) -> json_http.rejection(r, "invalid_json")
    Ok(#(seq, epoch, manifest_rev, manifest_hash, author_sub, raw_recs, sig_b64)) ->
      case v4_afk_auth.b64url_decode(sig_b64), decode_commit_records(raw_recs) {
        Ok(sig), Ok(records) -> {
          let commit =
            v4_store.CommitRequest(
              seq:,
              epoch:,
              manifest_rev:,
              manifest_hash:,
              author_sub:,
              records:,
              author_signature: sig,
            )
          case v4_store.commit_vault(storage, vault_id, actor_sub, commit) {
            Ok(#(head, etag)) -> {
              v4_approvals.broadcast(
                bus,
                vault_id,
                vault_event("vault.committed", head, None),
              )
              reply(200, v4_store.head_json(head))
              |> response.set_header("etag", etag)
            }
            Error(e) -> store_error(e)
          }
        }
        _, _ -> error(400, "invalid_commit")
      }
  }
}

fn decode_commit_records(
  rows: List(#(String, Int, String, String, Int, Int, String, String)),
) -> Result(List(v4_store.CommitRecord), Nil) {
  case rows {
    [] -> Ok([])
    [
      #(vault_id, epoch, item_id, field_key, ver, base_ver, nonce_b64, ct_b64),
      ..rest
    ] -> {
      use nonce <- result.try(v4_afk_auth.b64url_decode(nonce_b64))
      use ciphertext <- result.try(v4_afk_auth.b64url_decode(ct_b64))
      use tail <- result.try(decode_commit_records(rest))
      Ok([
        v4_store.CommitRecord(
          vault_id:,
          epoch:,
          item_id:,
          field_key:,
          ver:,
          base_ver:,
          nonce:,
          ciphertext:,
        ),
        ..tail
      ])
    }
  }
}

fn stage_vault_manifest(
  req: Request(mist.Connection),
  storage: Storage,
  vault_id: String,
  actor_sub: String,
) -> Response {
  case v4_store.read_head(storage, vault_id) {
    Error(e) -> store_error(e)
    Ok(#(head, _)) ->
      case is_active_member(head, actor_sub) {
        False -> error(403, "forbidden")
        True ->
          case read_raw_body(req, v4_manifest_stage_max_bytes) {
            Error(reason) -> json_http.rejection(reason, "invalid_body")
            Ok(bytes) ->
              case v4_store.stage_manifest(storage, vault_id, bytes) {
                Ok(digest) ->
                  reply(
                    201,
                    json.object([
                      #("staged_manifest_hash", json.string(digest)),
                      #("size", json.int(bit_array.byte_size(bytes))),
                    ]),
                  )
                Error(e) -> store_error(e)
              }
          }
      }
  }
}

fn update_manifest(
  req: Request(mist.Connection),
  storage: Storage,
  bus: Bus,
  vault_id: String,
  actor_sub: String,
) -> Response {
  let decoder = {
    use kind <- decode.field("kind", decode.string)
    use expected_manifest_rev <- decode.field(
      "expected_manifest_rev",
      decode.int,
    )
    use author_sig_b64 <- decode.field("author_signature", decode.string)
    use manifest_hash <- decode.field("manifest_hash", decode.string)
    use manifest_cbor_b64 <- decode.optional_field(
      "manifest_cbor",
      "",
      decode.string,
    )
    use staged_hash <- decode.optional_field(
      "staged_manifest_hash",
      "",
      decode.string,
    )
    use target_sub <- decode.optional_field("target_sub", "", decode.string)
    use target_subs_raw <- decode.optional_field(
      "target_subs",
      [],
      decode.list(decode.string),
    )
    use promote_owner_sub <- decode.optional_field(
      "promote_owner_sub",
      None,
      decode.optional(decode.string),
    )
    use role <- decode.optional_field("role", "member", decode.string)
    use next_epoch <- decode.optional_field("next_epoch", 0, decode.int)
    use new_key_version <- decode.optional_field(
      "new_key_version",
      0,
      decode.int,
    )
    use new_recovery_pub <- decode.optional_field(
      "new_recovery_pub",
      "",
      decode.string,
    )
    use new_rec_pk_b64 <- decode.optional_field(
      "new_recovery_sign_pk",
      "",
      decode.string,
    )
    use prev_rec_pk_b64 <- decode.optional_field(
      "prev_recovery_sign_pk",
      "",
      decode.string,
    )
    use rec_end_b64 <- decode.optional_field(
      "recovery_endorsement",
      "",
      decode.string,
    )
    use rotation_proof <- decode.optional_field(
      "rotation_proof",
      None,
      decode.optional(v4_store.rotation_proof_decoder()),
    )
    decode.success(#(
      kind,
      expected_manifest_rev,
      author_sig_b64,
      manifest_hash,
      manifest_cbor_b64,
      staged_hash,
      target_sub,
      target_subs_raw,
      promote_owner_sub,
      role,
      next_epoch,
      new_key_version,
      new_recovery_pub,
      new_rec_pk_b64,
      prev_rec_pk_b64,
      rec_end_b64,
      rotation_proof,
    ))
  }
  use read <- json_http.with_limited(req, v4_control_max_bytes, decoder)
  case read() {
    Error(reason) -> json_http.rejection(reason, "invalid_json")
    Ok(#(
      kind,
      expected_rev,
      author_sig_b64,
      mhash,
      mcbor_b64,
      staged_hash,
      target_sub,
      target_subs_raw,
      promote_owner_sub,
      role,
      next_epoch,
      new_kv,
      new_rec_pub,
      new_rec_pk_b64,
      prev_rec_pk_b64,
      rec_end_b64,
      rotation_proof,
    )) -> {
      let mcbor_res = case staged_hash, mcbor_b64 {
        h, _ if h != "" -> v4_store.read_staged_manifest(storage, vault_id, h)
        _, b if b != "" ->
          v4_afk_auth.b64url_decode(b)
          |> result.replace_error(v4_store.InvalidInput(
            "invalid_manifest_encoding",
          ))
        _, _ -> Error(v4_store.InvalidInput("missing_manifest"))
      }
      case mcbor_res, v4_afk_auth.b64url_decode(author_sig_b64) {
        Ok(mcbor), Ok(author_sig) -> {
          let target_subs = case target_subs_raw, target_sub {
            [], s if s != "" -> [s]
            subs, _ -> subs
          }
          let update_res = case kind {
            "auto_join" -> Ok(v4_store.AutoJoin(mhash, mcbor, rotation_proof))
            "role_change" ->
              Ok(v4_store.RoleChange(target_sub, role, mhash, mcbor))
            "remove_and_rekey" ->
              Ok(v4_store.RemoveMemberAndRekey(
                target_subs,
                promote_owner_sub,
                next_epoch,
                mhash,
                mcbor,
              ))
            "rotate_member_keys" -> {
              let new_rec_res = case new_rec_pk_b64 {
                "" -> Ok(None)
                b -> v4_afk_auth.b64url_decode(b) |> result.map(Some)
              }
              case
                new_rec_res,
                v4_afk_auth.b64url_decode(prev_rec_pk_b64),
                v4_afk_auth.b64url_decode(rec_end_b64)
              {
                Ok(new_rec_pk), Ok(prev_pk), Ok(end_sig) ->
                  Ok(v4_store.RotateMemberKeys(
                    target_sub,
                    new_kv,
                    new_rec_pub,
                    new_rec_pk,
                    prev_pk,
                    end_sig,
                    next_epoch,
                    mhash,
                    mcbor,
                  ))
                _, _, _ -> Error("invalid_rotation_encoding")
              }
            }
            _ -> Error("invalid_manifest_kind")
          }
          case update_res {
            Error(code) -> error(400, code)
            Ok(upd) ->
              case
                v4_store.update_manifest(
                  storage,
                  vault_id,
                  actor_sub,
                  expected_rev,
                  author_sig,
                  upd,
                )
              {
                Ok(#(head, etag, succession, removed_subs)) -> {
                  list.each(removed_subs, fn(sub) {
                    v4_approvals.broadcast_disconnect(bus, vault_id, sub)
                  })
                  v4_approvals.broadcast(
                    bus,
                    vault_id,
                    vault_event("manifest.updated", head, Some(succession)),
                  )
                  let succ_text = case succession {
                    True -> "true"
                    False -> "false"
                  }
                  reply(200, v4_store.head_json(head))
                  |> response.set_header("etag", etag)
                  |> response.set_header("x-manifest-succession", succ_text)
                }
                Error(e) -> store_error(e)
              }
          }
        }
        Error(e), _ -> store_error(e)
        _, Error(_) -> error(400, "invalid_manifest_encoding")
      }
    }
  }
}

fn read_vault_members(
  storage: Storage,
  vault_id: String,
  sub: String,
) -> Response {
  case v4_store.read_head(storage, vault_id) {
    Error(e) -> store_error(e)
    Ok(#(head, _)) ->
      case is_active_member(head, sub) {
        False -> error(403, "forbidden")
        True ->
          case v4_store.read_vault_directory_at(storage, head) {
            Ok(dir) -> {
              let pending = case
                list.any(head.members, fn(m) {
                  m.sub == sub && { m.role == "owner" || m.role == "admin" }
                })
              {
                True -> v4_store.read_pending_enrollments_at(storage, head)
                False -> []
              }
              reply(200, v4_store.directory_json_with_pending(dir, pending))
            }
            Error(e) -> store_error(e)
          }
      }
  }
}

fn read_vault_caller(
  storage: Storage,
  vault_id: String,
  sub: String,
  caller_id: String,
) -> Response {
  case v4_store.read_head(storage, vault_id) {
    Error(e) -> store_error(e)
    Ok(#(head, _)) ->
      case is_active_member(head, sub) {
        False -> error(403, "forbidden")
        True ->
          case v4_approvals.read_caller(storage, vault_id, caller_id) {
            Ok(#(caller, _)) ->
              reply(200, v4_approvals.caller_credential_json(caller))
            Error(v4_approvals.CallerUnauthorized) -> error(404, "not_found")
            Error(e) -> approval_error(e)
          }
      }
  }
}

fn read_vault_manifest(
  storage: Storage,
  vault_id: String,
  sub: String,
  rev_raw: String,
) -> Response {
  case int.parse(rev_raw) {
    Error(_) -> error(400, "invalid_manifest_rev")
    Ok(rev) if rev < 1 -> error(400, "invalid_manifest_rev")
    Ok(rev) ->
      case v4_store.read_head(storage, vault_id) {
        Error(e) -> store_error(e)
        Ok(#(head, _)) ->
          case is_active_member(head, sub) {
            False -> error(403, "forbidden")
            True ->
              case v4_store.read_manifest_at(storage, head, rev) {
                Ok(entry) -> {
                  let succ_text = case entry.succession {
                    True -> "true"
                    False -> "false"
                  }
                  let base =
                    response.new(200)
                    |> response.set_header("content-type", "application/cbor")
                    |> response.set_header(
                      "x-manifest-hash",
                      v4_afk_auth.sha256_hex(entry.manifest_cbor),
                    )
                    |> response.set_header(
                      "x-manifest-author",
                      entry.author_sub,
                    )
                    |> response.set_header(
                      "x-manifest-signature",
                      v4_afk_auth.b64url_encode(entry.author_signature),
                    )
                    |> response.set_header("x-manifest-succession", succ_text)
                  let with_proof = case entry.rotation_proof {
                    None -> base
                    Some(proof) ->
                      response.set_header(
                        base,
                        "x-manifest-rotation-proof",
                        json.to_string(v4_store.rotation_proof_json(proof)),
                      )
                  }
                  response.set_body(
                    with_proof,
                    mist.Bytes(bytes_tree.from_bit_array(entry.manifest_cbor)),
                  )
                }
                Error(e) -> store_error(e)
              }
          }
      }
  }
}

pub fn read_vault_blob(
  storage: Storage,
  vault_id: String,
  sub: String,
  digest: String,
) -> Response {
  case v4_afk_auth.valid_hex(digest, 64) {
    False -> error(400, "invalid_blob_digest")
    True ->
      case v4_store.read_head(storage, vault_id) {
        Error(e) -> store_error(e)
        Ok(#(head, _)) ->
          case is_active_member(head, sub) {
            False -> error(403, "forbidden")
            True ->
              case
                storage.read_object(v4_store.vault_blob_path(vault_id, digest))
              {
                Ok(obj) ->
                  case v4_afk_auth.sha256_hex(obj.bytes) == digest {
                    True ->
                      response.new(200)
                      |> response.set_header(
                        "content-type",
                        "application/octet-stream",
                      )
                      |> response.set_body(
                        mist.Bytes(bytes_tree.from_bit_array(obj.bytes)),
                      )
                    False ->
                      error(503, "storage_unavailable")
                      |> response.set_header("retry-after", "1")
                  }
                Error(port.NotFound) -> error(404, "not_found")
                Error(_) -> error(503, "storage_unavailable")
              }
          }
      }
  }
}

fn read_vault_log(
  storage: Storage,
  vault_id: String,
  sub: String,
  seq_raw: String,
) -> Response {
  case int.parse(seq_raw) {
    Error(_) -> error(400, "invalid_seq")
    Ok(seq) if seq < 1 -> error(400, "invalid_seq")
    Ok(seq) ->
      case v4_store.read_head(storage, vault_id) {
        Error(e) -> store_error(e)
        Ok(#(head, _)) ->
          case is_active_member(head, sub) {
            False -> error(403, "forbidden")
            True ->
              case v4_store.read_log_at(storage, head, seq) {
                Ok(bytes) ->
                  response.new(200)
                  |> response.set_header("content-type", "application/json")
                  |> response.set_body(
                    mist.Bytes(bytes_tree.from_bit_array(bytes)),
                  )
                Error(e) -> store_error(e)
              }
          }
      }
  }
}

fn put_vault_snapshot(
  req: Request(mist.Connection),
  storage: Storage,
  vault_id: String,
  sub: String,
  snap_id: String,
) -> Response {
  case v4_afk_auth.valid_ident(snap_id) {
    False -> error(400, "invalid_snapshot_id")
    True ->
      case v4_store.read_head(storage, vault_id) {
        Error(e) -> store_error(e)
        Ok(#(head, _)) ->
          case is_active_member(head, sub) {
            False -> error(403, "forbidden")
            True ->
              case read_raw_body(req, v4_blob_max_bytes) {
                Error(reason) -> json_http.rejection(reason, "invalid_body")
                Ok(bytes) ->
                  case
                    storage.put_if_none_match(
                      v4_store.vault_snapshot_path(vault_id, snap_id),
                      bytes,
                    )
                  {
                    Ok(_) -> empty(201)
                    Error(port.PreconditionFailed) ->
                      error(409, "snapshot_exists")
                    Error(port.OutcomeUnknown(_)) ->
                      error(504, "outcome_unknown")
                    Error(_) -> error(503, "storage_unavailable")
                  }
              }
          }
      }
  }
}

fn read_vault_snapshot(
  storage: Storage,
  vault_id: String,
  sub: String,
  snap_id: String,
) -> Response {
  case v4_afk_auth.valid_ident(snap_id) {
    False -> error(400, "invalid_snapshot_id")
    True ->
      case v4_store.read_head(storage, vault_id) {
        Error(e) -> store_error(e)
        Ok(#(head, _)) ->
          case is_active_member(head, sub) {
            False -> error(403, "forbidden")
            True ->
              case
                storage.read_object(v4_store.vault_snapshot_path(
                  vault_id,
                  snap_id,
                ))
              {
                Ok(obj) ->
                  response.new(200)
                  |> response.set_header(
                    "content-type",
                    "application/octet-stream",
                  )
                  |> response.set_body(
                    mist.Bytes(bytes_tree.from_bit_array(obj.bytes)),
                  )
                Error(port.NotFound) -> error(404, "not_found")
                Error(_) -> error(503, "storage_unavailable")
              }
          }
      }
  }
}

fn put_vault_blob(
  req: Request(mist.Connection),
  storage: Storage,
  vault_id: String,
  sub: String,
  digest: String,
) -> Response {
  case v4_afk_auth.valid_hex(digest, 64) {
    False -> error(400, "invalid_blob_digest")
    True ->
      case v4_store.read_head(storage, vault_id) {
        Error(e) -> store_error(e)
        Ok(#(head, _)) ->
          case is_active_member(head, sub) {
            False -> error(403, "forbidden")
            True ->
              case read_raw_body(req, v4_blob_max_bytes) {
                Error(reason) -> json_http.rejection(reason, "invalid_body")
                Ok(bytes) ->
                  case v4_afk_auth.sha256_hex(bytes) == digest {
                    False -> error(400, "digest_mismatch")
                    True ->
                      case
                        storage.put_if_none_match(
                          v4_store.vault_blob_path(vault_id, digest),
                          bytes,
                        )
                      {
                        Ok(_) -> empty(204)
                        Error(port.PreconditionFailed) ->
                          case
                            storage.read_object(v4_store.vault_blob_path(
                              vault_id,
                              digest,
                            ))
                          {
                            Ok(obj) ->
                              case v4_afk_auth.sha256_hex(obj.bytes) == digest {
                                True -> empty(204)
                                False -> error(409, "blob_digest_conflict")
                              }
                            Error(_) -> error(503, "storage_unavailable")
                          }
                        Error(port.OutcomeUnknown(_)) ->
                          error(504, "outcome_unknown")
                        Error(_) -> error(503, "storage_unavailable")
                      }
                  }
              }
          }
      }
  }
}

fn create_plugin_grant(
  req: Request(mist.Connection),
  storage: Storage,
  vault_id: String,
  actor_sub: String,
) -> Response {
  let decoder = {
    use grant_id <- decode.field("grant_id", decode.string)
    use plugin_id <- decode.field("plugin_id", decode.string)
    use grant_scope <- decode.field("scope", decode.string)
    use sig_b64 <- decode.field("author_signature", decode.string)
    decode.success(#(grant_id, plugin_id, grant_scope, sig_b64))
  }
  use read <- json_http.with_limited(req, v4_control_max_bytes, decoder)
  case read() {
    Error(reason) -> json_http.rejection(reason, "invalid_json")
    Ok(#(grant_id, plugin_id, grant_scope, sig_b64)) ->
      case v4_afk_auth.b64url_decode(sig_b64) {
        Error(_) -> error(400, "invalid_signature_encoding")
        Ok(author_signature) -> {
          let grant =
            v4_approvals.PluginGrant(
              grant_id:,
              vault_id:,
              plugin_id:,
              grant_scope:,
              granted_by: actor_sub,
              author_signature:,
              revoked: False,
              created_at: utc_time.now_seconds(),
            )
          case v4_approvals.create_plugin_grant(storage, grant) {
            Ok(saved) -> reply(201, v4_approvals.plugin_grant_json(saved))
            Error(e) -> approval_error(e)
          }
        }
      }
  }
}

fn list_plugin_grants(
  storage: Storage,
  vault_id: String,
  actor_sub: String,
) -> Response {
  case v4_store.read_head(storage, vault_id) {
    Error(e) -> store_error(e)
    Ok(#(head, _)) ->
      case is_active_member(head, actor_sub) {
        False -> error(403, "forbidden")
        True ->
          case v4_approvals.list_plugin_grants(storage, vault_id) {
            Ok(grants) ->
              reply(
                200,
                json.object([
                  #(
                    "grants",
                    json.array(grants, v4_approvals.plugin_grant_json),
                  ),
                ]),
              )
            Error(e) -> approval_error(e)
          }
      }
  }
}

fn read_plugin_grant(
  storage: Storage,
  vault_id: String,
  actor_sub: String,
  grant_id: String,
) -> Response {
  case v4_store.read_head(storage, vault_id) {
    Error(e) -> store_error(e)
    Ok(#(head, _)) ->
      case is_active_member(head, actor_sub) {
        False -> error(403, "forbidden")
        True ->
          case v4_approvals.read_plugin_grant(storage, vault_id, grant_id) {
            Ok(g) -> reply(200, v4_approvals.plugin_grant_json(g))
            Error(e) -> approval_error(e)
          }
      }
  }
}

fn revoke_plugin_grant(
  storage: Storage,
  vault_id: String,
  actor_sub: String,
  grant_id: String,
) -> Response {
  case v4_store.read_head(storage, vault_id) {
    Error(e) -> store_error(e)
    Ok(#(head, _)) ->
      case v4_store.find_active_member(head, actor_sub) {
        Ok(m) if m.role == "owner" || m.role == "admin" ->
          case v4_approvals.revoke_plugin_grant(storage, vault_id, grant_id) {
            Ok(_) -> empty(204)
            Error(e) -> approval_error(e)
          }
        _ -> error(403, "forbidden")
      }
  }
}

fn register_caller(
  req: Request(mist.Connection),
  storage: Storage,
  actor_sub: String,
) -> Response {
  let decoder = {
    use vault_id <- decode.field("vault_id", decode.string)
    use caller_id <- decode.field("caller_id", decode.string)
    use disk_pk_hash <- decode.field("disk_pk_hash", decode.string)
    use caller_sign_pk_b64 <- decode.field("caller_sign_pk", decode.string)
    use reg_sig_b64 <- decode.field("registration_sig", decode.string)
    decode.success(#(
      vault_id,
      caller_id,
      disk_pk_hash,
      caller_sign_pk_b64,
      reg_sig_b64,
    ))
  }
  use read <- json_http.with_limited(req, v4_control_max_bytes, decoder)
  case read() {
    Error(reason) -> json_http.rejection(reason, "invalid_json")
    Ok(#(vault_id, caller_id, disk_pk_hash, pk_b64, reg_b64)) ->
      case
        v4_afk_auth.b64url_decode(pk_b64),
        v4_afk_auth.b64url_decode(reg_b64)
      {
        Ok(caller_sign_pk), Ok(registration_sig) ->
          case
            v4_approvals.register_caller(
              storage,
              vault_id,
              caller_id,
              disk_pk_hash,
              caller_sign_pk,
              registration_sig,
              actor_sub,
            )
          {
            Ok(#(caller, token)) ->
              reply(
                201,
                json.object([
                  #("caller_id", json.string(caller.caller_id)),
                  #("vault_id", json.string(caller.vault_id)),
                  #("caller_token", json.string(token)),
                ]),
              )
            Error(e) -> approval_error(e)
          }
        _, _ -> error(400, "invalid_encoding")
      }
  }
}

fn revoke_caller_http(
  storage: Storage,
  vault_id: String,
  actor_sub: String,
  caller_id: String,
) -> Response {
  case v4_store.read_head(storage, vault_id) {
    Error(e) -> store_error(e)
    Ok(#(head, _)) ->
      case is_active_member(head, actor_sub) {
        False -> error(403, "forbidden")
        True ->
          case v4_approvals.revoke_caller(storage, vault_id, caller_id) {
            Ok(_) -> empty(204)
            Error(e) -> approval_error(e)
          }
      }
  }
}

fn list_vault_approvals(
  storage: Storage,
  vault_id: String,
  actor_sub: String,
) -> Response {
  case v4_store.read_head(storage, vault_id) {
    Error(e) -> store_error(e)
    Ok(#(head, _)) ->
      case is_active_member(head, actor_sub) {
        False -> error(403, "forbidden")
        True -> {
          let now = utc_time.now_seconds()
          case v4_approvals.list_pending_approvals(storage, vault_id, now) {
            Ok(list_recs) ->
              reply(
                200,
                json.object([
                  #(
                    "approvals",
                    json.array(list_recs, fn(r) {
                      v4_approvals.approval_json_at(r, now)
                    }),
                  ),
                ]),
              )
            Error(e) -> approval_error(e)
          }
        }
      }
  }
}

fn submit_approval(
  req: Request(mist.Connection),
  storage: Storage,
  bus: Bus,
  req_id: String,
) -> Response {
  case extract_caller_token(req) {
    None -> error(401, "unauthorized")
    Some(caller_token) -> {
      let now = utc_time.now_seconds()
      let decoder = {
        use vault_id <- decode.field("vault_id", decode.string)
        use caller_id <- decode.field("caller_id", decode.string)
        use source <- decode.field("source", decode.string)
        use grant_kind <- decode.optional_field(
          "grant_kind",
          "once",
          decode.string,
        )
        use request_envelope <- decode.field("request_envelope", decode.string)
        use created_at <- decode.optional_field("created_at", now, decode.int)
        use ttl_secs <- decode.field("ttl_secs", decode.int)
        use req_eph_pk_b64 <- decode.field("req_eph_pk", decode.string)
        use eph_is_memory_only <- decode.field(
          "eph_is_memory_only",
          decode.bool,
        )
        use caller_signature <- decode.field("caller_signature", decode.string)
        decode.success(#(
          vault_id,
          caller_id,
          source,
          grant_kind,
          request_envelope,
          created_at,
          ttl_secs,
          req_eph_pk_b64,
          eph_is_memory_only,
          caller_signature,
        ))
      }
      use read <- json_http.with_limited(req, v4_control_max_bytes, decoder)
      case read() {
        Error(reason) -> json_http.rejection(reason, "invalid_json")
        Ok(#(
          vault_id,
          caller_id,
          source,
          grant_kind,
          request_envelope,
          created_at,
          ttl_secs,
          req_eph_pk_b64,
          eph_is_memory_only,
          caller_signature,
        )) -> {
          let rec =
            v4_approvals.ApprovalRecord(
              req_id:,
              vault_id:,
              caller_id:,
              source:,
              grant_kind:,
              request_envelope:,
              created_at:,
              ttl_secs:,
              req_eph_pk_hash: "",
              req_eph_pk_b64:,
              eph_is_memory_only:,
              caller_signature:,
              caller_sign_pk: "",
              registered_by: "",
              registration_sig: "",
              status: v4_approvals.Pending,
            )
          case
            v4_approvals.submit_approval(storage, bus, caller_token, rec, now)
          {
            Ok(saved) -> reply(201, v4_approvals.approval_json_at(saved, now))
            Error(e) -> approval_error(e)
          }
        }
      }
    }
  }
}

fn read_approval_http(
  req: Request(mist.Connection),
  storage: Storage,
  req_id: String,
) -> Response {
  case extract_caller_token(req) {
    None -> error(401, "unauthorized")
    Some(_) ->
      case v4_approvals.read_approval(storage, req_id) {
        Error(e) -> approval_error(e)
        Ok(#(rec, _)) ->
          case authorize_approval_reader(req, storage, rec) {
            Error(rejection) -> rejection
            Ok(_) ->
              reply(
                200,
                v4_approvals.approval_json_at(rec, utc_time.now_seconds()),
              )
          }
      }
  }
}

fn decide_approval(
  req: Request(mist.Connection),
  storage: Storage,
  bus: Bus,
  req_id: String,
  actor_sub: String,
) -> Response {
  let now = utc_time.now_seconds()
  let decoder = {
    use decision <- decode.field("decision", decode.string)
    use response_envelope <- decode.field("response_envelope", decode.string)
    use approver_signature <- decode.field("approver_signature", decode.string)
    use blob_ref <- decode.optional_field(
      "blob_ref",
      None,
      decode.optional(decode.string),
    )
    use blob_sha256 <- decode.optional_field(
      "blob_sha256",
      None,
      decode.optional(decode.string),
    )
    use plugin_grant_id <- decode.optional_field(
      "plugin_grant_id",
      None,
      decode.optional(decode.string),
    )
    decode.success(#(
      decision,
      response_envelope,
      approver_signature,
      blob_ref,
      blob_sha256,
      plugin_grant_id,
    ))
  }
  use read <- json_http.with_limited(req, v4_control_max_bytes, decoder)
  case read() {
    Error(reason) -> json_http.rejection(reason, "invalid_json")
    Ok(#(
      decision,
      response_envelope,
      approver_signature,
      blob_ref,
      blob_sha256,
      plugin_grant_id,
    )) ->
      case
        v4_approvals.decide_approval(
          storage,
          bus,
          req_id,
          decision,
          actor_sub,
          response_envelope,
          approver_signature,
          blob_ref,
          blob_sha256,
          plugin_grant_id,
          now,
        )
      {
        Ok(resolved) -> reply(200, v4_approvals.approval_json_at(resolved, now))
        Error(v4_approvals.AlreadyDecided(terminal)) ->
          reply(
            409,
            json.object([
              #("error", json.string("already_decided")),
              #("terminal", v4_approvals.approval_json_at(terminal, now)),
            ]),
          )
        Error(e) -> approval_error(e)
      }
  }
}

fn put_approval_blob(
  req: Request(mist.Connection),
  storage: Storage,
  req_id: String,
  blob_ref: String,
  actor_sub: String,
) -> Response {
  let expected = case request.get_header(req, "x-blob-sha256") {
    Ok(v) if v != "" -> Some(v)
    _ -> None
  }
  case v4_approvals.read_approval(storage, req_id) {
    Error(e) -> approval_error(e)
    Ok(#(rec, _)) ->
      case v4_store.read_head(storage, rec.vault_id) {
        Error(_) -> error(404, "not_found")
        Ok(#(head, _)) ->
          case is_active_member(head, actor_sub) {
            False -> error(404, "not_found")
            True ->
              case rec.status {
                v4_approvals.Resolved(_, _, _, _, _, _, _) ->
                  error(409, "request_not_pending")
                v4_approvals.Pending -> {
                  let now = utc_time.now_seconds()
                  case
                    v4_approvals.validity_status(
                      rec.created_at,
                      rec.ttl_secs,
                      now,
                    )
                  {
                    Error(e) -> approval_error(e)
                    Ok(Nil) ->
                      case read_raw_body(req, v4_blob_max_bytes) {
                        Error(reason) ->
                          json_http.rejection(reason, "invalid_body")
                        Ok(bytes) ->
                          case
                            v4_approvals.put_approval_blob(
                              storage,
                              req_id,
                              blob_ref,
                              bytes,
                              expected,
                              now,
                            )
                          {
                            Ok(digest) ->
                              reply(
                                201,
                                json.object([
                                  #("blob_ref", json.string(blob_ref)),
                                  #("sha256", json.string(digest)),
                                  #(
                                    "size",
                                    json.int(bit_array.byte_size(bytes)),
                                  ),
                                ]),
                              )
                            Error(e) -> approval_error(e)
                          }
                      }
                  }
                }
              }
          }
      }
  }
}

fn get_approval_blob(
  req: Request(mist.Connection),
  storage: Storage,
  req_id: String,
  blob_ref: String,
) -> Response {
  case extract_caller_token(req) {
    None -> error(401, "unauthorized")
    Some(_) ->
      case v4_approvals.read_approval(storage, req_id) {
        Error(e) -> approval_error(e)
        Ok(#(rec, _)) ->
          case authorize_approval_reader(req, storage, rec) {
            Error(rejection) -> rejection
            Ok(_) ->
              case v4_approvals.get_approval_blob(storage, req_id, blob_ref) {
                Ok(bytes) ->
                  response.new(200)
                  |> response.set_header(
                    "content-type",
                    "application/octet-stream",
                  )
                  |> response.set_header("cache-control", "private, no-store")
                  |> response.set_body(
                    mist.Bytes(bytes_tree.from_bit_array(bytes)),
                  )
                Error(e) -> approval_error(e)
              }
          }
      }
  }
}

type WsMsg {
  WsPayload(String)
  WsAuthExpired
}

type WsState {
  WsAwaitingAuth(process.Subject(WsMsg), process.Timer)
  WsSubscribed(String, String, String)
}

fn ws_session_still_valid(
  storage: Storage,
  vault_id: String,
  sub: String,
  bearer: String,
) -> Bool {
  case v4_afk_auth.verify_session_bearer(storage, bearer) {
    Ok(session) if session.sub == sub ->
      case v4_store.read_head(storage, vault_id) {
        Ok(#(head, _)) -> is_active_member(head, sub)
        Error(_) -> False
      }
    _ -> False
  }
}

fn is_removal_event_for(payload: String, sub: String) -> Bool {
  let decoder = {
    use event <- decode.field("event", decode.string)
    use target <- decode.field("sub", decode.string)
    decode.success(#(event, target))
  }
  case json.parse(payload, decoder) {
    Ok(#("member.removed", target)) -> target == sub
    _ -> False
  }
}

fn approvals_websocket(
  req: Request(mist.Connection),
  bus: Bus,
  storage: Storage,
  vault_id: String,
) -> Response {
  case v4_afk_auth.valid_hex(vault_id, 32) {
    False -> error(400, "invalid_vault_id")
    True -> {
      let ch = v4_approvals.approval_channel(vault_id)
      mist.websocket(
        request: req,
        on_init: fn(_) {
          let subject = process.new_subject()
          let timer =
            process.send_after(subject, v4_ws_auth_timeout_ms, WsAuthExpired)
          #(
            WsAwaitingAuth(subject, timer),
            Some(process.new_selector() |> process.select(subject)),
          )
        },
        on_close: fn(state) {
          case state {
            WsAwaitingAuth(_, timer) -> {
              let _ = process.cancel_timer(timer)
              Nil
            }
            WsSubscribed(channel, _, _) -> sync_events.unsubscribe(bus, channel)
          }
        },
        handler: fn(state, msg, conn) {
          case state, msg {
            WsAwaitingAuth(subject, timer), mist.Text(bearer) ->
              case process.cancel_timer(timer) {
                process.TimerNotFound -> mist.stop()
                process.Cancelled(_) ->
                  case v4_afk_auth.verify_session_bearer(storage, bearer) {
                    Error(_) -> mist.stop()
                    Ok(session) ->
                      case v4_store.read_head(storage, vault_id) {
                        Ok(#(head, _)) ->
                          case is_active_member(head, session.sub) {
                            False -> mist.stop()
                            True ->
                              case
                                sync_events.subscribe(bus, ch, fn(payload) {
                                  process.send(subject, WsPayload(payload))
                                })
                              {
                                Ok(_) -> {
                                  // Subscribe first, then fetch the snapshot so no commit falls in the gap.
                                  let sent = case
                                    v4_store.read_head(storage, vault_id)
                                  {
                                    Ok(#(fresh, _)) ->
                                      case
                                        is_active_member(fresh, session.sub)
                                      {
                                        True ->
                                          result.is_ok(mist.send_text_frame(
                                            conn,
                                            vault_event(
                                              "vault.connected",
                                              fresh,
                                              None,
                                            ),
                                          ))
                                        False -> False
                                      }
                                    Error(_) -> False
                                  }
                                  case sent {
                                    True ->
                                      mist.continue(WsSubscribed(
                                        ch,
                                        session.sub,
                                        bearer,
                                      ))
                                    False -> {
                                      sync_events.unsubscribe(bus, ch)
                                      mist.stop()
                                    }
                                  }
                                }
                                Error(_) -> mist.stop()
                              }
                          }
                        Error(_) -> mist.stop()
                      }
                  }
              }
            WsAwaitingAuth(_, _), _ -> mist.stop()
            WsSubscribed(_, _, _), mist.Custom(WsAuthExpired) ->
              mist.continue(state)
            WsSubscribed(_, sub, bearer), mist.Custom(WsPayload(payload)) ->
              case
                payload == "disconnect"
                || is_removal_event_for(payload, sub)
                || !ws_session_still_valid(storage, vault_id, sub, bearer)
              {
                True -> mist.stop()
                False ->
                  case mist.send_text_frame(conn, payload) {
                    Ok(_) -> mist.continue(state)
                    Error(_) -> mist.stop()
                  }
              }
            WsSubscribed(_, sub, bearer), mist.Text("ping") ->
              case ws_session_still_valid(storage, vault_id, sub, bearer) {
                False -> mist.stop()
                True ->
                  case mist.send_text_frame(conn, "{\"pong\":true}") {
                    Ok(_) -> mist.continue(state)
                    Error(_) -> mist.stop()
                  }
              }
            WsSubscribed(_, _, _), _ -> mist.stop()
          }
        },
      )
    }
  }
}

fn read_raw_body(
  req: Request(mist.Connection),
  max_bytes: Int,
) -> Result(BitArray, json_http.ReadError) {
  use _ <- result.try(json_http.check_length(req, max_bytes))
  use stream <- result.try(
    mist.stream(req) |> result.replace_error(json_http.InvalidJson),
  )
  read_raw_chunks(stream, bytes_tree.new(), max_bytes)
}

fn read_raw_chunks(
  stream: fn(Int) -> Result(mist.Chunk, mist.ReadError),
  acc: bytes_tree.BytesTree,
  remaining: Int,
) -> Result(BitArray, json_http.ReadError) {
  case stream(v4_read_chunk_bytes) {
    Ok(mist.Chunk(chunk, next)) -> {
      let size = bit_array.byte_size(chunk)
      case size > remaining {
        True -> Error(json_http.TooLarge)
        False ->
          read_raw_chunks(next, bytes_tree.append(acc, chunk), remaining - size)
      }
    }
    Ok(mist.Done) -> Ok(bytes_tree.to_bit_array(acc))
    Error(_) -> Error(json_http.InvalidJson)
  }
}

fn store_error(err: v4_store.StoreError) -> Response {
  case err {
    v4_store.NotFound -> error(404, "not_found")
    v4_store.KeysetExists(_) -> error(409, "keyset_exists")
    v4_store.VersionConflict(msg) -> error(409, msg)
    v4_store.RollbackDetected -> error(409, "rollback_detected")
    v4_store.EpochStale -> error(409, "epoch_stale")
    v4_store.RekeyRequired -> error(409, "rekey_required")
    v4_store.ManifestConflict -> error(409, "manifest_conflict")
    v4_store.PinnedKeyMismatch(sub) ->
      reply(
        409,
        json.object([
          #("error", json.string("pinned_key_mismatch")),
          #("sub", json.string(sub)),
        ]),
      )
    v4_store.InvalidSignature -> error(403, "invalid_signature")
    v4_store.Forbidden -> error(403, "forbidden")
    v4_store.InvalidInput(msg) -> error(400, msg)
    v4_store.OutcomeUnknown -> error(504, "outcome_unknown")
    v4_store.StorageUnavailable ->
      error(503, "storage_unavailable")
      |> response.set_header("retry-after", "1")
  }
}

fn approval_error(err: v4_approvals.ApprovalError) -> Response {
  case err {
    v4_approvals.InvalidRequest(msg) -> error(400, msg)
    v4_approvals.CallerUnauthorized -> error(403, "caller_unauthorized")
    v4_approvals.AlreadyExists -> error(409, "request_already_exists")
    v4_approvals.AlreadyDecided(_) -> error(409, "already_decided")
    v4_approvals.NotPending -> error(409, "request_not_pending")
    v4_approvals.TooManyPending -> error(429, "too_many_pending_approvals")
    v4_approvals.Expired -> error(410, "request_expired")
    v4_approvals.NotFound -> error(404, "not_found")
    v4_approvals.BlobDigestMismatch -> error(400, "digest_mismatch")
    v4_approvals.OutcomeUnknown -> error(504, "outcome_unknown")
    v4_approvals.StorageFailure ->
      error(503, "storage_unavailable")
      |> response.set_header("retry-after", "1")
  }
}

fn lease_request(req: Request(mist.Connection), storage, id, parts, actor) {
  let body = case req.method {
    Get | Delete -> Ok(<<>>)
    _ -> read_raw_body(req, 4096)
  }
  case body {
    Error(e) ->
      json_http.rejection(e, case actor {
        None -> "invalid_claim_token"
        _ -> "invalid_lease"
      })
    Ok(raw) ->
      case actor {
        None ->
          v4_leases.handle(
            storage,
            id,
            req.method,
            parts,
            None,
            raw,
            utc_time.now_seconds,
          )
        Some(sub) -> member_lease(storage, id, req.method, parts, sub, raw)
      }
  }
}

pub fn member_lease(storage, id, method, parts, sub, raw) {
  case v4_store.read_head(storage, id) {
    Error(e) -> store_error(e)
    Ok(#(head, _)) ->
      case is_active_member(head, sub) {
        False -> error(403, "forbidden")
        True ->
          v4_leases.handle(
            storage,
            id,
            method,
            parts,
            Some(sub),
            raw,
            utc_time.now_seconds,
          )
      }
  }
}

pub fn vault_event(event, head: v4_store.VaultHead, succession) {
  let extra = case succession {
    None -> #("seq", json.int(head.seq))
    Some(b) -> #("succession", json.bool(b))
  }
  json.object([
    #("event", json.string(event)),
    #("vault_id", json.string(head.vault_id)),
    #("manifest_rev", json.int(head.manifest_rev)),
    #("epoch", json.int(head.epoch)),
    extra,
  ])
  |> json.to_string
}
