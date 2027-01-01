import droppass/bootstrap
import droppass/json_http
import droppass/lease_http
import droppass/remote_relay
import droppass/sync_codec
import droppass/sync_events.{Created, Duplicate, Local, RateLimited}
import droppass/sync_http
import droppass/sync_state.{
  type Head, AwaitingSnapshot, Blob, BlobObject, BlobRef, Candidate, Delete,
  Deleting, Inline, Metadata, Put, ReclaimAfter,
}
import droppass/sync_store
import gleam/bit_array
import gleam/crypto
import gleam/dict
import gleam/erlang/process
import gleam/http/request
import gleam/http/response
import gleam/int
import gleam/io
import gleam/list
import gleam/option.{None, Some}
import gleam/otp/actor
import gleam/result
import gleam/string
import open_loop/storage/port
import v4_test

pub fn main() {
  pending_limit()
  control_limits()
  storage_errors()
  cleanup_codec()
  concurrent_checkpoints()
  scheduled_checkpoints()
  blob_lifecycle()
  concurrent_sweep()
  reserved_revival()
  legacy_blob()
  lease_halves()
  bootstrap_public_split()
  agent_submit_signature()
  let assert True = remote_relay.mldsa87_supported()
  io.println("mldsa87_supported OK")
  v4_test.run()
}

@external(erlang, "crypto", "generate_key")
fn mldsa87_generate_key(
  alg: MldsaAlg,
  params: List(Nil),
) -> #(BitArray, BitArray)

@external(erlang, "crypto", "sign")
fn mldsa87_sign(
  alg: MldsaAlg,
  digest: option.Option(Nil),
  message: BitArray,
  secret_key: BitArray,
) -> BitArray

type MldsaAlg {
  Mldsa87
}

fn agent_submit_signature() {
  let #(pk, sk) = mldsa87_generate_key(Mldsa87, [])
  let #(other_pk, _) = mldsa87_generate_key(Mldsa87, [])
  let framed =
    remote_relay.relay_submit_message("vault1", "req1", 1234, "rcpt", "opaque")
  let sig = mldsa87_sign(Mldsa87, None, framed, sk)
  let assert True =
    remote_relay.verify_agent_submit(
      "vault1",
      "req1",
      1234,
      "rcpt",
      "opaque",
      sig,
      pk,
    )
  let assert False =
    remote_relay.verify_agent_submit(
      "vault1",
      "req1",
      1234,
      "rcpt",
      "tampered",
      sig,
      pk,
    )
  let assert False =
    remote_relay.verify_agent_submit(
      "vault1",
      "req1",
      1234,
      "rcpt",
      "opaque",
      sig,
      other_pk,
    )
  let assert False =
    remote_relay.verify_agent_submit(
      "vault1",
      "req1",
      1234,
      "rcpt",
      "opaque",
      <<>>,
      pk,
    )
  io.println("agent_submit_signature OK")
}

fn control_limits() {
  let req = request.new()
  let assert Error(json_http.LengthRequired) = json_http.check_length(req, 10)
  let assert Error(json_http.LengthRequired) =
    json_http.check_length(request.set_header(req, "content-length", "bad"), 10)
  let assert Ok(_) =
    json_http.check_length(request.set_header(req, "content-length", "10"), 10)
  let assert Error(json_http.TooLarge) =
    json_http.check_length(request.set_header(req, "content-length", "11"), 10)
  io.println("control_limits OK")
}

fn storage_errors() {
  let unknown =
    sync_http.sync_error(sync_store.Backend(port.OutcomeUnknown("private")))
  let assert 504 = unknown.status
  let unavailable =
    sync_http.sync_error(sync_store.Backend(port.ConnectionFailed("private")))
  let assert 503 = unavailable.status
  let assert Ok("1") = response.get_header(unavailable, "retry-after")
  io.println("storage_errors OK")
}

fn cleanup_codec() {
  let id = string.repeat("a", 32)
  let empty = sync_state.empty()
  let initial = sync_codec.VaultHead(empty, <<>>, <<0:256>>, id)
  let assert Ok(raw) = sync_codec.encode_head(initial) |> bit_array.to_string
  let old = string.replace(raw, "\"pending_tombstone_cleanup\":[],", "")
  let assert False = string.contains(old, "pending_tombstone_cleanup")
  let assert Ok(sync_codec.LiveHead(decoded)) =
    sync_codec.decode_stored_head(bit_array.from_string(old))
  let assert True = decoded == initial
  let assert Ok(state) =
    sync_state.append(
      empty,
      sync_state.Candidate(0, None, id, [sync_state.Delete(id)]),
      1,
    )
  let assert [item] = dict.keys(state.pending_tombstone_cleanup)
  let assert True = item == id
  let updated = sync_codec.VaultHead(..initial, state:)
  let assert Ok(sync_codec.LiveHead(saved)) =
    sync_codec.decode_stored_head(sync_codec.encode_head(updated))
  let assert True = saved == updated
  io.println("cleanup_codec OK")
}

@external(erlang, "droppass_compaction_ffi", "start")
fn start() -> actor.StartResult(Nil)

@external(erlang, "droppass_compaction_ffi", "submit")
fn submit(vault: String, work: fn() -> Nil) -> Nil

fn concurrent_checkpoints() {
  let assert Ok(_) = start()
  let started = process.new_subject()
  let done = process.new_subject()
  list.each(["a", "a", "a", "b", "c", "d", "e"], fn(vault) {
    submit(vault, fn() {
      let gate = process.new_subject()
      process.send(started, #(vault, gate))
      let assert Ok(Nil) = process.receive(gate, 2000)
      process.send(done, vault)
    })
  })
  let first =
    list.map([1, 2, 3, 4], fn(_) {
      let assert Ok(pair) = process.receive(started, 1000)
      pair
    })
  let assert ["a", "b", "c", "d"] =
    list.map(first, fn(pair) { pair.0 }) |> list.sort(string.compare)
  let assert Error(_) = process.receive(started, 20)
  list.each(first, fn(pair) { process.send(pair.1, Nil) })
  let last =
    list.map([1, 2], fn(_) {
      let assert Ok(#(vault, gate)) = process.receive(started, 1000)
      process.send(gate, Nil)
      vault
    })
  let assert ["a", "e"] = list.sort(last, string.compare)
  list.each([1, 2, 3, 4, 5, 6], fn(_) {
    let assert Ok(_) = process.receive(done, 1000)
    Nil
  })
  let assert Error(_) = process.receive(started, 20)
  io.println("concurrent_checkpoints OK")
}

fn pending_limit() {
  let assert Ok(_) = sync_events.start_local()
  let put = fn(scope, id) {
    sync_events.put_once_capped(
      Local,
      #(scope, id),
      scope <> id,
      "pending:x",
      120,
      16,
    )
  }
  int.range(1, 17, Nil, fn(_, i) {
    let assert Ok(Created) = put("a", int.to_string(i))
    Nil
  })
  let assert Ok(Duplicate) = put("a", "1")
  let assert Ok(RateLimited) = put("a", "17")
  let assert Ok(None) = sync_events.read_value(Local, "a17")
  let assert Ok(Created) = put("b", "17")
  let respond = fn(previous) {
    sync_events.replace_value(Local, "a1", previous, "reply:y", "ready", #(
      "a",
      "1",
    ))
  }
  let assert Ok(False) = respond("pending:wrong")
  let assert Ok(RateLimited) = put("a", "17")
  let assert Ok(True) = respond("pending:x")
  let assert Ok(Duplicate) = put("a", "1")
  let assert Ok(Created) = put("a", "17")
  io.println("pending_limit OK")
}

@external(erlang, "droppass_compaction_ffi", "schedule")
fn schedule(vault: String, delay: Int, work: fn() -> Nil) -> Nil

fn scheduled_checkpoints() {
  let events = process.new_subject()
  schedule("timer", 60, fn() { process.send(events, "cancelled") })
  schedule("timer", 20, fn() { process.send(events, "first") })
  schedule("timer", 70, fn() { process.send(events, "later") })
  let assert Error(_) = process.receive(events, 0)
  let assert Ok("first") = process.receive(events, 1000)
  let assert Error(_) = process.receive(events, 80)
  io.println("scheduled_checkpoints OK")
}

// A local mailbox holds a single in-memory object map for synchronous calls.
// Each conditional write checks the actual ETag supplied by the store.
fn fixture() -> port.Storage {
  let cell = process.new_subject()
  process.send(cell, #(0, dict.new()))
  let read = fn(path) {
    let assert Ok(pair) = process.receive(cell, 0)
    process.send(cell, pair)
    dict.get(pair.1, path) |> result.replace_error(port.NotFound)
  }
  port.new(
    mode: "test",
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
          let tag = int.to_string(n + 1)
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

fn state(storage: port.Storage) {
  let assert Ok(#(head, _)) = sync_store.read_head(storage, "v")
  head.state
}

fn link(item: String, timestamp: Int, digest: String) {
  Put(Blob(item, "field"), timestamp, BlobObject(digest))
}

fn setup() {
  let storage = fixture()
  let id = string.repeat("a", 32)
  let old = string.repeat("b", 64)
  let new = string.repeat("c", 64)
  let objects = "vaults/v/objects/" <> id
  let path = objects <> "/blob/" <> id <> "/"
  let head = sync_codec.VaultHead(sync_state.empty(), <<>>, <<0:256>>, id)
  let assert Ok(_) =
    storage.put_if_none_match("vaults/v/head", sync_codec.encode_head(head))
  let assert Ok(_) = storage.put_if_none_match(path <> old, <<1>>)
  let assert Ok(_) = storage.put_if_none_match(path <> new, <<2>>)
  let assert Ok(_) = append(storage, id, 0, link(id, 1, old))
  #(storage, id, old, new, path, objects)
}

fn append(
  storage: port.Storage,
  id: String,
  after: Int,
  mutation: sync_state.Mutation,
) {
  sync_store.append(
    storage,
    "v",
    id,
    after,
    int.to_string(after),
    [mutation],
    fn(_, _) { Nil },
  )
}

fn apply(head: Head, mutation: sync_state.Mutation) {
  let assert Ok(next) =
    sync_state.append(
      head,
      Candidate(head.sequence, head.last_operation, "next", [mutation]),
      1,
    )
  next
}

fn blob_lifecycle() {
  let #(storage, id, old, new, path, objects) = setup()
  let ref = BlobRef(id, old)
  let shared =
    apply(state(storage), Put(Blob(id, "second"), 2, BlobObject(old)))
  let assert 0 = dict.size(apply(shared, link(id, 3, new)).retired_blobs)
  let assert Ok(_) = append(storage, id, 1, link(id, 2, new))
  let marked = state(storage)
  let assert Ok(AwaitingSnapshot(2)) = dict.get(marked.retired_blobs, ref)
  let assert False =
    dict.has_key(apply(marked, link(id, 3, old)).retired_blobs, ref)
  let deleted = apply(marked, Delete(id))
  let assert 0 = dict.size(deleted.retired_blobs)
  let assert True = dict.has_key(deleted.pending_tombstone_cleanup, id)

  let reject =
    port.Storage(..storage, put_if_match: fn(_, _, _) {
      Error(port.PreconditionFailed)
    })
  let assert Error(sync_store.Backend(port.PreconditionFailed)) =
    sync_store.compact_at(reject, "v", id, "lost", 100, 300)
  let assert Error(port.NotFound) = storage.stat(objects <> "/snapshot/lost")
  let assert Ok(Some(300)) = sync_store.maintain_at(storage, "v", "s", 100, 300)
  let waiting = state(storage)
  let assert Ok(ReclaimAfter(400)) = dict.get(waiting.retired_blobs, ref)
  let assert Ok(Some(1)) =
    sync_store.maintain_at(storage, "v", "unused", 399, 300)
  let assert Error(sync_store.Backend(port.PreconditionFailed)) =
    sync_store.maintain_at(reject, "v", "unused", 400, 300)
  let assert Ok(_) = storage.stat(path <> old)
  let assert True = state(storage) == waiting

  let failing =
    port.Storage(..storage, delete: fn(key) {
      let assert True = key == path <> old
      let assert Ok(Deleting) = dict.get(state(storage).retired_blobs, ref)
      Error(port.ConnectionFailed("transient"))
    })
  let assert Ok(Some(30)) =
    sync_store.maintain_at(failing, "v", "unused", 400, 300)
  let assert Ok(Deleting) = dict.get(state(storage).retired_blobs, ref)
  let assert Error(sync_store.MissingBlob) =
    append(storage, id, 2, link(id, 4, old))
  let assert Ok(None) = sync_store.maintain_at(storage, "v", "unused", 430, 300)
  let assert Error(port.NotFound) = storage.stat(path <> old)
  let assert Ok(_) = storage.stat(path <> new)
  let assert 0 = dict.size(state(storage).retired_blobs)
  let assert True = state(storage).snapshot == waiting.snapshot

  // Losing updates also remain in the log until a covering checkpoint.
  let assert Ok(_) = storage.put_if_none_match(path <> old, <<1>>)
  let assert Ok(_) = append(storage, id, 2, link(id, 0, old))
  let assert Ok(AwaitingSnapshot(3)) =
    dict.get(state(storage).retired_blobs, ref)
  let assert Ok(Some(300)) =
    sync_store.maintain_at(storage, "v", "s2", 500, 300)
  let assert Ok(None) = sync_store.maintain_at(storage, "v", "unused", 800, 300)
  let assert Error(port.NotFound) = storage.stat(path <> old)
  let assert Ok(_) = storage.stat(path <> new)
  io.println("blob_lifecycle OK")
}

fn reserved_revival() {
  let #(storage, id, old, new, path, objects) = setup()
  let assert Ok(_) = append(storage, id, 1, link(id, 2, new))
  let restore = link(id, 3, old)
  let reserved =
    Candidate(2, state(storage).last_operation, "reserved", [restore])
  let assert Ok(_) = sync_store.compact_at(storage, "v", id, "s", 100, 300)
  let assert Error(sync_store.MissingBlob) = append(storage, id, 2, restore)
  let slot = objects <> "/log/3"
  let assert Error(port.NotFound) = storage.stat(slot)
  let assert Ok(_) =
    storage.put_if_none_match(slot, sync_codec.stored_candidate(reserved, id))
  let assert Ok(Some(30)) =
    sync_store.maintain_at(storage, "v", "unused", 400, 300)
  let assert Ok(#(2, Some(30))) =
    sync_store.compact_at(storage, "v", id, "s2", 400, 300)
  let assert Ok(ReclaimAfter(400)) =
    dict.get(state(storage).retired_blobs, BlobRef(id, old))
  let assert Ok(_) = storage.stat(path <> old)
  let assert Ok(sync_store.Appended(4, 4)) =
    append(storage, id, 2, Put(Metadata(id), 4, Inline(<<0>>)))
  let assert False =
    dict.has_key(state(storage).retired_blobs, BlobRef(id, old))
  let assert Ok(rev) = dict.get(state(storage).records, Blob(id, "field"))
  let assert True = rev.digest == Some(old)
  io.println("reserved_revival OK")
}

fn legacy_blob() {
  let #(storage, id, old, _, _, _) = setup()
  let assert Ok(raw) = storage.read_object("vaults/v/head")
  let assert Ok(text) = bit_array.to_string(raw.bytes)
  let legacy =
    text
    |> string.replace(",\"digest\":\"" <> old <> "\"", "")
    |> string.replace("\"retired_blobs\":[],", "")
  let assert False =
    string.contains(legacy, "digest")
    || string.contains(legacy, "retired_blobs")
  let assert Ok(_) =
    storage.put_if_match(
      "vaults/v/head",
      raw.etag,
      bit_array.from_string(legacy),
    )
  let assert Ok(before) = dict.get(state(storage).records, Blob(id, "field"))
  let assert None = before.digest
  let assert Ok(_) = sync_store.compact_at(storage, "v", id, "s", 100, 300)
  let assert Ok(after) = dict.get(state(storage).records, Blob(id, "field"))
  let assert True = after.digest == Some(old)
  io.println("legacy_blob OK")
}

// Force a competing publication between the S3 DELETE and cleanup CAS.
// The retry must keep the winning publication without repeating the DELETE.
fn concurrent_sweep() {
  let #(storage, id, old, new, path, _) = setup()
  let assert Ok(_) = append(storage, id, 1, link(id, 2, new))
  let assert Ok(Some(300)) = sync_store.maintain_at(storage, "v", "s", 100, 300)
  let assert Ok(Some(1)) =
    sync_store.maintain_at(storage, "v", "unused", 399, 300)
  let assert Ok(_) = storage.stat(path <> old)
  let racing =
    port.Storage(..storage, delete: fn(key) {
      let assert True = key == path <> old
      let assert Ok(Deleting) =
        dict.get(state(storage).retired_blobs, BlobRef(id, old))
      let assert Ok(_) = storage.stat(key)
      let assert Ok(_) = storage.delete(key)
      let assert Ok(_) =
        append(storage, id, 2, Put(Metadata(id), 3, Inline(<<0>>)))
      Ok(Nil)
    })
  let assert Ok(None) = sync_store.maintain_at(racing, "v", "unused", 400, 300)
  let assert Error(port.NotFound) = storage.stat(path <> old)
  let assert 3 = state(storage).sequence
  let assert 0 = dict.size(state(storage).retired_blobs)
  io.println("concurrent_sweep OK")
}

fn lease_halves() {
  let token = crypto.strong_random_bytes(32)
  let share = crypto.strong_random_bytes(32)
  let lease =
    lease_http.Lease(crypto.hash(crypto.Sha256, token), share, Some(100))
  let assert Ok(stored) =
    lease_http.decode_lease(lease_http.encode_lease(lease))
  let assert True = stored == lease
  let assert Ok(text) = bit_array.to_string(lease_http.encode_lease(lease))
  // Only the half, the verifier and the deadline are persisted.
  let assert False = string.contains(text, bit_array.base64_encode(token, True))
  let assert lease_http.Granted(granted, Some(100)) =
    lease_http.claim(stored, token, 99)
  let assert True = granted == share
  let assert lease_http.Expired = lease_http.claim(stored, token, 100)
  let assert lease_http.Unavailable =
    lease_http.claim(stored, crypto.strong_random_bytes(32), 99)
  let open = lease_http.Lease(..lease, expires: None)
  let assert lease_http.Granted(_, None) =
    lease_http.claim(open, token, 1_000_000)
  let assert Error(_) = lease_http.decode_lease(<<"{\"v\":2}":utf8>>)
  let assert Error(_) =
    lease_http.decode_lease(
      bit_array.from_string(string.replace(
        text,
        bit_array.base64_encode(share, True),
        "AAAA",
      )),
    )
  let assert True =
    lease_http.lease_path(string.repeat("a", 32), "g", string.repeat("b", 32))
    == "vaults/"
    <> string.repeat("a", 32)
    <> "/objects/g/lease/"
    <> string.repeat("b", 32)
  io.println("lease_halves OK")
}

fn bootstrap_public_split() {
  let pk = crypto.strong_random_bytes(2592)
  let vault =
    crypto.hash(crypto.Sha256, pk)
    |> bit_array.base16_encode
    |> string.lowercase
    |> string.slice(0, 32)
  let id_bytes = bit_array.from_string(vault)
  let salt = <<0:128>>
  let kdf = <<0x84, 0x1a, 0x00, 0x01, 0x00, 0x00, 0x03, 0x04, 0x18, 0x20>>
  let check = <<0x82, 0x4c, 0:96, 0x58, 0x30, 0:384>>
  let descriptor =
    <<0x59, 0x20, 0xfd, 0x83, 0x59, 0x0a, 0x20, pk:bits, 0x59, 0x04, 0xc0, 0:9728,
      0x59, 0x12, 0x13, 0:37016>>
  let full =
    <<0x86, 0x03, 0x78, 0x20, id_bytes:bits, 0x50, salt:bits, kdf:bits,
      check:bits, descriptor:bits>>
  let assert Ok(pub_bytes) = bootstrap.public(vault, full)
  let expected =
    <<0x85, 0x03, 0x78, 0x20, id_bytes:bits, 0x50, salt:bits, kdf:bits,
      descriptor:bits>>
  let assert True = pub_bytes == expected
  let assert False = bit_array.byte_size(pub_bytes) == bit_array.byte_size(full)
  let assert Error(Nil) = bootstrap.public(string.repeat("0", 32), full)
  let assert Error(Nil) = bootstrap.public(vault, pub_bytes)
  io.println("bootstrap_public_split OK")
}
