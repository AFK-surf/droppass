import droppass/v4_afk_auth as auth
import droppass/v4_leases
import gleam/bit_array
import gleam/bytes_tree
import gleam/crypto
import gleam/http.{Delete, Get, Patch, Post, Put}
import gleam/http/response
import gleam/io
import gleam/json
import gleam/option.{None, Some}
import gleam/string
import mist
import open_loop/storage/port
import v4_test

pub fn run() {
  let storage = v4_test.mem_storage()
  let id = string.repeat("a", 32)
  let key = "v4/vaults/" <> id <> "/leases/" <> id <> ".json"
  let t = crypto.strong_random_bytes(32)
  let b = fn(x) { json.string(auth.b64url_encode(x)) }
  let body =
    json.object([
      #("verifier", b(crypto.hash(crypto.Sha256, t))),
      #("share", b(crypto.strong_random_bytes(32))),
      #("expires", json.int(100)),
    ])
  let claim = fn(x) { json.object([#("claim_token", b(x))]) }
  let patch = fn(n) { json.object([#("expires", json.int(n))]) }
  let call = fn(method, request, now) {
    let #(parts, sub) = case method {
      Post -> #([id, "claim"], None)
      Get -> #([], Some("alice"))
      _ -> #([id], Some("alice"))
    }
    v4_leases.handle(
      storage,
      id,
      method,
      parts,
      sub,
      json.to_string(request) |> bit_array.from_string,
      fn() { now },
    ).status
  }
  let assert 400 = call(Put, body, 100)
  let assert 201 = call(Put, body, 10)
  let indexed =
    port.Storage(..storage, list: fn(_) {
      Ok([port.Entry(key, False, 1, None)])
    })
  let listing = fn(now) {
    let response =
      v4_leases.handle(indexed, id, Get, [], Some("alice"), <<>>, fn() { now })
    let assert Ok("no-store") = response.get_header(response, "cache-control")
    let assert mist.Bytes(bytes) = response.body
    let assert Ok(text) = bit_array.to_string(bytes_tree.to_bit_array(bytes))
    text
  }
  let assert True = string.contains(listing(11), id)
  let assert False =
    string.contains(listing(11), "share")
    || string.contains(listing(11), "verifier")
  let assert "{\"leases\":[]}" = listing(100)
  let assert Error(port.NotFound) = storage.read_object(key)
  let failed = fn(reason) {
    let broken = port.Storage(..storage, list: fn(_) { Error(reason) })
    v4_leases.handle(broken, id, Get, [], Some("alice"), <<>>, fn() { 11 })
  }
  let retry = failed(port.ConnectionFailed("offline"))
  let assert 503 = retry.status
  let assert Ok("1") = response.get_header(retry, "retry-after")
  let assert 504 = failed(port.OutcomeUnknown("timeout")).status
  let assert 201 = call(Put, body, 10)
  let assert 400 = call(Post, claim(<<1>>), 11)
  let assert 409 = call(Put, body, 10)
  let assert 410 = call(Post, claim(crypto.strong_random_bytes(32)), 11)
  let assert 200 = call(Post, claim(t), 99)
  let wrong =
    v4_leases.handle(
      storage,
      id,
      Post,
      [id, "claim"],
      None,
      claim(crypto.strong_random_bytes(32))
        |> json.to_string
        |> bit_array.from_string,
      fn() { 100 },
    )
  let assert 410 = wrong.status
  let assert mist.Bytes(msg) = wrong.body
  let assert Ok("{\"error\":\"lease_unavailable\"}") =
    bytes_tree.to_bit_array(msg) |> bit_array.to_string
  let assert Ok(_) = storage.read_object(key)
  let assert 400 = call(Patch, json.object([]), 100)
  let assert Ok(_) = storage.read_object(key)
  let assert 410 = call(Post, claim(t), 100)
  let assert Error(port.NotFound) = storage.read_object(key)
  let assert 201 = call(Put, body, 10)
  let assert 200 = call(Patch, patch(200), 20)
  let assert 200 = call(Post, claim(t), 110)
  let assert 200 = call(Patch, patch(120), 111)
  let assert 410 = call(Patch, patch(210), 120)
  let assert Error(port.NotFound) = storage.read_object(key)
  let assert 201 = call(Put, body, 10)
  let assert 204 = call(Patch, patch(20), 20)
  let assert Error(port.NotFound) = storage.read_object(key)
  let assert 201 = call(Put, body, 10)
  let assert 204 = call(Delete, json.null(), 11)
  let assert 204 = call(Delete, json.null(), 11)
  let assert 410 = call(Post, claim(t), 12)
  // Unclaimed expired leases are physically deleted by the periodic sweeper.
  let sweep_vault_a = string.repeat("b", 32)
  let sweep_vault_b = string.repeat("c", 32)
  let expired_id = string.repeat("1", 32)
  let live_id = string.repeat("2", 32)
  let expired_key =
    "v4/vaults/" <> sweep_vault_a <> "/leases/" <> expired_id <> ".json"
  let live_key =
    "v4/vaults/" <> sweep_vault_b <> "/leases/" <> live_id <> ".json"
  let put_lease = fn(vault, lease_id, exp) {
    let payload =
      json.object([
        #("verifier", b(crypto.hash(crypto.Sha256, t))),
        #("share", b(crypto.strong_random_bytes(32))),
        #("expires", json.int(exp)),
      ])
      |> json.to_string
      |> bit_array.from_string
    let assert 201 =
      v4_leases.handle(
        storage,
        vault,
        Put,
        [lease_id],
        Some("alice"),
        payload,
        fn() { 10 },
      ).status
  }
  put_lease(sweep_vault_a, expired_id, 50)
  put_lease(sweep_vault_b, live_id, 200)
  // Hierarchical listing.
  let hier_storage =
    port.Storage(..storage, list: fn(prefix) {
      case prefix {
        "v4/vaults" ->
          Ok([
            port.Entry("v4/vaults/" <> sweep_vault_a, True, 0, None),
            port.Entry("v4/vaults/" <> sweep_vault_b, True, 0, None),
          ])
        p if p == "v4/vaults/" <> sweep_vault_a ->
          Ok([port.Entry(p <> "/leases", True, 0, None)])
        p if p == "v4/vaults/" <> sweep_vault_b ->
          Ok([port.Entry(p <> "/leases", True, 0, None)])
        p if p == "v4/vaults/" <> sweep_vault_a <> "/leases" ->
          Ok([port.Entry(expired_key, False, 1, None)])
        p if p == "v4/vaults/" <> sweep_vault_b <> "/leases" ->
          Ok([port.Entry(live_key, False, 1, None)])
        _ -> Ok([])
      }
    })
  let assert 1 = v4_leases.sweep_expired(hier_storage, fn() { 60 })
  let assert Error(port.NotFound) = storage.read_object(expired_key)
  let assert Ok(_) = storage.read_object(live_key)
  // Flat object-store listing.
  put_lease(sweep_vault_a, expired_id, 50)
  let flat_storage =
    port.Storage(..storage, list: fn(prefix) {
      case prefix {
        "v4/vaults" ->
          Ok([
            port.Entry(expired_key, False, 1, None),
            port.Entry(live_key, False, 1, None),
          ])
        _ -> Ok([])
      }
    })
  let assert 1 = v4_leases.sweep_expired(flat_storage, fn() { 50 })
  let assert Error(port.NotFound) = storage.read_object(expired_key)
  let assert Ok(_) = storage.read_object(live_key)
  io.println("v4_leases OK")
}
