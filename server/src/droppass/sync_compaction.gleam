import droppass/sync_store
import gleam/bit_array
import gleam/crypto
import gleam/otp/actor
import gleam/otp/supervision
import gleam/string
import open_loop/storage/port.{type Storage}

pub fn supervised() -> supervision.ChildSpecification(Nil) {
  supervision.worker(start)
}

pub fn request(storage: Storage, vault: String) -> Nil {
  submit(vault, fn() {
    let id = crypto.strong_random_bytes(16)
      |> bit_array.base16_encode
      |> string.lowercase
    let _ = sync_store.compact_if_due(storage, vault, id)
    Nil
  })
}

@external(erlang, "droppass_compaction_ffi", "start")
fn start() -> actor.StartResult(Nil)

@external(erlang, "droppass_compaction_ffi", "submit")
fn submit(vault: String, work: fn() -> Nil) -> Nil
