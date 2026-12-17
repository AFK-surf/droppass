import droppass/json_http
import droppass/sync_codec
import droppass/sync_events.{Created, Duplicate, Local, RateLimited}
import droppass/sync_http
import droppass/sync_state
import droppass/sync_store
import gleam/bit_array
import gleam/dict
import gleam/erlang/process
import gleam/http/request
import gleam/http/response
import gleam/int
import gleam/io
import gleam/list
import gleam/option.{None}
import gleam/otp/actor
import gleam/string
import open_loop/storage/port

pub fn main() {
  pending_limit()
  control_limits()
  storage_errors()
  cleanup_codec()
  concurrent_checkpoints()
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
