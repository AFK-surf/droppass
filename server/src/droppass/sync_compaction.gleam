import droppass/sync_store
import gleam/bit_array
import gleam/crypto
import gleam/option.{type Option, None, Some}
import gleam/otp/actor
import gleam/otp/supervision
import gleam/string
import open_loop/storage/port.{type Storage}

pub fn supervised() -> supervision.ChildSpecification(Nil) {
  supervision.worker(start)
}

pub fn request(storage: Storage, vault: String, grace: Int) -> Nil {
  submit(vault, work(storage, vault, grace))
}

pub fn wake_after(
  storage: Storage,
  vault: String,
  grace: Int,
  delay: Option(Int),
) -> Nil {
  case delay {
    None -> Nil
    Some(seconds) ->
      schedule(vault, seconds * 1000, work(storage, vault, grace))
  }
}

fn work(storage: Storage, vault: String, grace: Int) -> fn() -> Nil {
  fn() {
    let id =
      crypto.strong_random_bytes(16)
      |> bit_array.base16_encode
      |> string.lowercase
    case sync_store.maintain(storage, vault, id, grace) {
      Ok(delay) -> wake_after(storage, vault, grace, delay)
      Error(sync_store.Backend(port.NotFound)) -> Nil
      Error(sync_store.Backend(_)) ->
        wake_after(
          storage,
          vault,
          grace,
          Some(sync_store.blob_reclaim_retry_seconds),
        )
      Error(_) -> Nil
    }
  }
}

@external(erlang, "droppass_compaction_ffi", "schedule")
fn schedule(vault: String, delay_ms: Int, work: fn() -> Nil) -> Nil

@external(erlang, "droppass_compaction_ffi", "start")
fn start() -> actor.StartResult(Nil)

@external(erlang, "droppass_compaction_ffi", "submit")
fn submit(vault: String, work: fn() -> Nil) -> Nil
