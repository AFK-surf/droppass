//// The head ETag is the only publication fence. A log object may exist before
//// publication, but readers never follow a sequence beyond the captured head.

import droppass/sync_blob_store
import droppass/sync_codec.{
  type SnapshotData, type VaultHead, DeletedHead, LiveHead, SnapshotData, SnapshotRecord, VacantHead, VaultHead,
}
import droppass/sync_state.{
  type Candidate, type Conflict, type Mutation, Candidate, Snapshot,
}
import gleam/bit_array
import gleam/crypto
import gleam/dict
import gleam/int
import gleam/json
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string
import open_loop/storage/port.{type Storage, type StorageError}


pub type SyncError {
  Backend(StorageError)
  InvalidObject(String)
  Conflict(Conflict)
  InvalidCursor
  MissingBlob
  ReusedOperation
  VaultDeleted
  Unauthorized
}

pub type Appended {
  Appended(sequence: Int, head: Int)
}

pub type Pull {
  Pull(
    head: Int,
    through: Int,
    snapshot: Option(SnapshotData),
    changes: List(Candidate),
  )
}

pub fn pull(storage: Storage, vault: String, generation: String, after: Int) -> Result(Pull, SyncError) {
  use #(head, _) <- result.try(read_generation(storage, vault, generation))
  let objects = object_namespace(vault, generation)
  let committed = head.state.sequence
  case after < 0 || after > committed {
    True -> Error(InvalidCursor)
    False if after == committed -> Ok(Pull(committed, after, None, []))
    False ->
      case head.state.snapshot {
        Some(Snapshot(id, through, _)) if after < through -> {
          use snapshot <- result.map(read_snapshot(storage, objects, id, through))
          Pull(committed, through, Some(snapshot), [])
        }
        _ -> {
          let next = after + 1
          use candidate <- result.map(read_candidate(storage, objects, generation, next))
          Pull(committed, next, None, [candidate])
        }
      }
  }
}

pub fn create(
  storage: Storage,
  vault: String,
  bootstrap: BitArray,
  verifier: BitArray,
) -> Result(Nil, SyncError) {
  let generation = crypto.strong_random_bytes(16) |> bit_array.base16_encode |> string.lowercase
  let key = head_path(vault)
  let head = sync_codec.encode_head(VaultHead(sync_state.empty(), bootstrap, verifier, generation))
  let publication = case storage.put_if_none_match(key, head) {
    Error(port.PreconditionFailed) -> {
      use current <- result.try(storage.read_object(key))
      case sync_codec.decode_stored_head(current.bytes) {
        Ok(VacantHead) -> storage.put_if_match(key, current.etag, head)
        _ -> Error(port.PreconditionFailed)
      }
    }
    other -> other
  }
  publication |> result.replace(Nil) |> result.map_error(Backend)
}

pub fn read_head(
  storage: Storage,
  vault: String,
) -> Result(#(VaultHead, String), SyncError) {
  use object <- result.try(
    storage.read_object(head_path(vault)) |> result.map_error(Backend),
  )
  use head <- result.try(sync_codec.decode_stored_head(object.bytes) |> result.map_error(InvalidObject))
  case head {
    LiveHead(value) -> Ok(#(value, object.etag))
    DeletedHead(_, _) -> Error(VaultDeleted)
    VacantHead -> Error(Backend(port.NotFound))
  }
}

fn read_generation(storage: Storage, vault: String, generation: String) -> Result(#(VaultHead, String), SyncError) {
  use #(head, etag) <- result.try(read_head(storage, vault))
  case head.generation == generation {
    True -> Ok(#(head, etag))
    False -> Error(VaultDeleted)
  }
}

pub fn object_namespace(vault: String, generation: String) -> String {
  vault <> "/objects/" <> generation
}

pub fn append(
  storage: Storage,
  vault: String,
  generation: String,
  after: Int,
  operation: String,
  mutations: List(Mutation),
  notified: fn(Int, Bool) -> Nil,
) -> Result(Appended, SyncError) {
  use #(head, etag) <- result.try(read_generation(storage, vault, generation))
  let objects = object_namespace(vault, generation)
  use existing <- result.try(find_operation(
    storage,
    objects,
    generation,
    after,
    head.state.sequence,
    operation,
    mutations,
  ))
  case existing {
    Some(sequence) -> Ok(Appended(sequence, head.state.sequence))
    None -> {
      let candidate =
        Candidate(
          head.state.sequence,
          head.state.last_operation,
          operation,
          mutations,
        )
      let encoded = sync_codec.stored_candidate(candidate, generation)
      use next <- result.try(
        sync_state.append(head.state, candidate, bit_array.byte_size(encoded))
        |> result.map_error(Conflict),
      )
      use _ <- result.try(validate_blob_links(storage, objects, mutations))
      let sequence = next.sequence
      let key = log_path(objects, sequence)
      case storage.put_if_none_match(key, encoded) {
        Ok(_) -> {
          case
            publish(storage, vault, etag, VaultHead(..head, state: next))
          {
            Ok(_) -> {
              notified(sequence, sync_state.snapshot_due(next))
              delete_committed_blobs(storage, objects, mutations)
              Ok(Appended(sequence, sequence))
            }
            Error(Backend(port.PreconditionFailed)) -> {
              clean_retired_object(storage, vault, generation, key)
              append(
                storage,
                vault,
                generation,
                after,
                operation,
                mutations,
                notified,
              )
            }
            Error(error) -> Error(error)
          }
        }
        Error(port.PreconditionFailed) -> {
          // The reserved sequence has one immutable candidate. A helper
          // applies exactly the same transition as its original writer.
          use #(reserved, encoded_bytes) <- result.try(read_sized_candidate(
            storage,
            objects,
            generation,
            sequence,
          ))
          use helped <- result.try(
            sync_state.append(head.state, reserved, encoded_bytes)
            |> result.map_error(Conflict),
          )
          case
            publish(storage, vault, etag, VaultHead(..head, state: helped))
          {
            Ok(_) -> {
              notified(sequence, sync_state.snapshot_due(helped))
              delete_committed_blobs(storage, objects, reserved.mutations)
              append(
                storage,
                vault,
                generation,
                after,
                operation,
                mutations,
                notified,
              )
            }
            Error(Backend(port.PreconditionFailed)) ->
              append(
                storage,
                vault,
                generation,
                after,
                operation,
                mutations,
                notified,
              )
            Error(error) -> Error(error)
          }
        }
        Error(error) -> Error(Backend(error))
      }
    }
  }
}

fn clean_retired_object(storage: Storage, vault: String, generation: String, path: String) -> Nil {
  case read_generation(storage, vault, generation) {
    Error(VaultDeleted) | Error(Backend(port.NotFound)) -> {
      let _ = storage.delete(path)
      Nil
    }
    _ -> Nil
  }
}

pub fn delete_vault(
  storage: Storage,
  vault: String,
  verifier: BitArray,
  on_deleted: fn(String) -> Nil,
) -> Result(Nil, SyncError) {
  delete_generation(storage, vault, verifier, None, on_deleted)
}

fn delete_generation(
  storage: Storage,
  vault: String,
  verifier: BitArray,
  expected: Option(String),
  on_deleted: fn(String) -> Nil,
) -> Result(Nil, SyncError) {
  let key = head_path(vault)
  use object <- result.try(storage.read_object(key) |> result.map_error(Backend))
  use decoded <- result.try(sync_codec.decode_stored_head(object.bytes) |> result.map_error(InvalidObject))
  case decoded {
    VacantHead -> case expected {
      Some(_) -> Error(VaultDeleted)
      None -> Error(Backend(port.NotFound))
    }
    DeletedHead(stored, generation) -> {
      use _ <- result.try(check_deletion(generation, expected, stored, verifier))
      // An earlier attempt may have stopped just after committing deletion.
      on_deleted(generation)
      purge_vault(storage, vault, generation, object.etag)
    }
    LiveHead(head) -> {
      use _ <- result.try(check_deletion(head.generation, expected, head.verifier, verifier))
      case storage.put_if_match(key, object.etag, sync_codec.deleted_head(verifier, head.generation)) {
        Ok(etag) -> {
          on_deleted(head.generation)
          purge_vault(storage, vault, head.generation, etag)
        }
        Error(port.PreconditionFailed) ->
          delete_generation(storage, vault, verifier, Some(head.generation), on_deleted)
        Error(error) -> Error(Backend(error))
      }
    }
  }
}

fn check_deletion(
  generation: String,
  expected: Option(String),
  stored: BitArray,
  verifier: BitArray,
) -> Result(Nil, SyncError) {
  case expected {
    Some(id) if id != generation -> Error(VaultDeleted)
    _ -> case crypto.secure_compare(verifier, stored) {
      True -> Ok(Nil)
      False -> Error(Unauthorized)
    }
  }
}

fn purge_vault(storage: Storage, vault: String, generation: String, etag: String) -> Result(Nil, SyncError) {
  let head = head_path(vault)
  use paths <- result.try(vault_objects(storage, "vaults/" <> object_namespace(vault, generation)))
  use marker <- result.try(storage.read_object(head) |> result.map_error(Backend))
  case marker.etag == etag {
    False -> Error(VaultDeleted)
    True -> {
      use _ <- result.try(list.try_fold(paths, Nil, fn(_, path) {
        case storage.delete(path) {
          Ok(_) | Error(port.NotFound) -> Ok(Nil)
          Error(error) -> Error(Backend(error))
        }
      }))
      case storage.put_if_match(head, etag, sync_codec.vacant_head(generation)) {
        Error(port.PreconditionFailed) -> Error(VaultDeleted)
        other -> result.replace(other, Nil) |> result.map_error(Backend)
      }
    }
  }
}

fn vault_objects(storage: Storage, prefix: String) -> Result(List(String), SyncError) {
  use entries <- result.try(storage.list(prefix) |> result.map_error(Backend))
  list.try_fold(entries, [], fn(paths, entry) {
    case entry.is_dir {
      False -> Ok([entry.path, ..paths])
      True -> {
        use children <- result.map(vault_objects(storage, entry.path))
        list.append(children, paths)
      }
    }
  })
}

fn find_operation(
  storage: Storage,
  objects: String,
  generation: String,
  after: Int,
  through: Int,
  operation: String,
  mutations: List(Mutation),
) -> Result(Option(Int), SyncError) {
  case after < 0 || after > through {
    True -> Error(InvalidCursor)
    False ->
      find_committed(storage, objects, generation, after + 1, through, operation, mutations)
  }
}

fn find_committed(
  storage: Storage,
  objects: String,
  generation: String,
  sequence: Int,
  through: Int,
  operation: String,
  mutations: List(Mutation),
) -> Result(Option(Int), SyncError) {
  case sequence > through {
    True -> Ok(None)
    False -> {
      use committed <- result.try(read_candidate(storage, objects, generation, sequence))
      case committed.operation == operation, committed.mutations == mutations {
        True, True -> Ok(Some(sequence))
        True, False -> Error(ReusedOperation)
        False, _ ->
          find_committed(
            storage,
            objects,
            generation,
            sequence + 1,
            through,
            operation,
            mutations,
          )
      }
    }
  }
}

pub fn read_candidate(
  storage: Storage,
  objects: String,
  generation: String,
  sequence: Int,
) -> Result(Candidate, SyncError) {
  read_sized_candidate(storage, objects, generation, sequence) |> result.map(fn(row) { row.0 })
}

fn read_sized_candidate(
  storage: Storage,
  objects: String,
  generation: String,
  sequence: Int,
) -> Result(#(Candidate, Int), SyncError) {
  use object <- result.try(
    storage.read_object(log_path(objects, sequence)) |> result.map_error(Backend),
  )
  use text <- result.try(
    bit_array.to_string(object.bytes)
    |> result.replace_error(InvalidObject("invalid log encoding")),
  )
  use candidate <- result.try(
    json.parse(text, sync_codec.stored_candidate_decoder(generation))
    |> result.replace_error(InvalidObject("invalid log candidate")),
  )
  case candidate.predecessor + 1 == sequence {
    True -> Ok(#(candidate, bit_array.byte_size(object.bytes)))
    False -> Error(InvalidObject("log sequence does not match its key"))
  }
}

fn validate_blob_links(storage: Storage, vault: String, mutations: List(Mutation)) -> Result(Nil, SyncError) {
  list.try_fold(mutations, Nil, fn(_, mutation) {
    case mutation {
      sync_state.Put(sync_state.Blob(item, _), _, sync_state.BlobObject(digest)) ->
        case storage.stat(sync_blob_store.object_path(vault, item, digest)) {
          Ok(_) -> Ok(Nil)
          Error(port.NotFound) -> Error(MissingBlob)
          Error(error) -> Error(Backend(error))
        }
      _ -> Ok(Nil)
    }
  })
}

fn delete_committed_blobs(storage: Storage, vault: String, mutations: List(Mutation)) -> Nil {
  list.each(mutations, fn(mutation) {
    case mutation {
      sync_state.Delete(item) -> {
        // Immediate best effort. The durable pending set survives a crash.
        let _ = sync_blob_store.delete_item(storage, vault, item)
        Nil
      }
      _ -> Nil
    }
  })
}

pub fn compact(storage: Storage, vault: String, generation: String, snapshot_id: String) -> Result(Int, SyncError) {
  use #(head, etag) <- result.try(read_generation(storage, vault, generation))
  compact_head(storage, vault, snapshot_id, head, etag, False)
}

pub fn compact_if_due(storage: Storage, vault: String, snapshot_id: String) -> Result(Int, SyncError) {
  use #(head, etag) <- result.try(read_head(storage, vault))
  case sync_state.snapshot_due(head.state) {
    True -> compact_head(storage, vault, snapshot_id, head, etag, True)
    False -> Ok(head.state.sequence)
  }
}

fn read_snapshot(storage: Storage, objects: String, id: String, through: Int) -> Result(SnapshotData, SyncError) {
  use object <- result.try(storage.read_object(snapshot_path(objects, id)) |> result.map_error(Backend))
  use text <- result.try(bit_array.to_string(object.bytes)
    |> result.replace_error(InvalidObject("invalid snapshot bytes")))
  use snapshot <- result.try(json.parse(text, sync_codec.snapshot_data_decoder())
    |> result.replace_error(InvalidObject("invalid snapshot")))
  case snapshot.through == through {
    True -> Ok(snapshot)
    False -> Error(InvalidObject("snapshot cursor mismatch"))
  }
}

// Consume each winning revision exactly once, whether from the previous
// checkpoint or a newer immutable segment. Never publish a partial snapshot.
fn collect(records: List(sync_codec.SnapshotRecord), wanted: dict.Dict(sync_state.RecordKey, sync_state.Revision),
  found: List(sync_codec.SnapshotRecord)) {
  list.fold(records, #(wanted, found), fn(acc, record) {
    let #(missing, entries) = acc
    case record.mutation {
      sync_state.Delete(_) -> acc
      sync_state.Put(key, timestamp, _) -> case dict.get(missing, key) {
        Ok(rev) if rev.sequence == record.sequence && rev.operation == record.operation && rev.timestamp == timestamp ->
          #(dict.delete(missing, key), [record, ..entries])
        _ -> acc
      }
    }
  })
}

fn compact_head(
  storage: Storage, vault: String, snapshot_id: String, head: VaultHead,
  etag: String, only_if_smaller: Bool,
) -> Result(Int, SyncError) {
  let sequence = head.state.sequence
  let objects = object_namespace(vault, head.generation)
  use #(through, previous) <- result.try(case head.state.snapshot {
    None -> Ok(#(0, []))
    Some(snapshot) -> {
      use data <- result.map(read_snapshot(storage, objects, snapshot.key, snapshot.through))
      #(snapshot.through, data.records)
    }
  })
  let #(missing, retained) = collect(previous, head.state.records, [])
  let sequences = dict.values(missing) |> list.map(fn(rev) { rev.sequence }) |> list.unique
  use #(missing, entries) <- result.try(
    list.try_fold(sequences, #(missing, retained), fn(acc, seq) {
      case seq > through && seq <= sequence {
        False -> Error(InvalidObject("a checkpoint revision is missing"))
        True -> {
          use source <- result.map(read_candidate(storage, objects, head.generation, seq))
          let records = list.map(source.mutations, fn(m) { SnapshotRecord(m, source.operation, seq) })
          collect(records, acc.0, acc.1)
        }
      }
    }),
  )
  use _ <- result.try(case dict.size(missing) {
    0 -> Ok(Nil)
    _ -> Error(InvalidObject("a committed revision is missing"))
  })
  let object =
    SnapshotData(sequence, entries, head.state.tombstones)
    |> sync_codec.snapshot_json
    |> sync_codec.bytes
  let encoded_bytes = bit_array.byte_size(object)
  let previous_bytes = case head.state.snapshot {
    Some(snapshot) -> snapshot.encoded_bytes
    None -> 0
  }
  case only_if_smaller && encoded_bytes >= previous_bytes + head.state.replay_bytes {
    True -> Ok(sequence)
    False -> publish_snapshot(storage, vault, snapshot_id, head, etag, object, encoded_bytes)
  }
}

fn publish_snapshot(
  storage: Storage, vault: String, snapshot_id: String, head: VaultHead,
  etag: String, object: BitArray, encoded_bytes: Int,
) -> Result(Int, SyncError) {
  let sequence = head.state.sequence
  let objects = object_namespace(vault, head.generation)
  let path = snapshot_path(objects, snapshot_id)
  use _ <- result.try(
    storage.put_if_none_match(path, object)
    |> result.map_error(Backend),
  )
  // Tombstones are irrevocable. A lost CAS or failed delete keeps the
  // cleanup obligation durable, and no live item's digest is reclaimed.
  let pending = dict.filter(head.state.pending_tombstone_cleanup, fn(item, _) {
    case sync_blob_store.delete_item(storage, objects, item) {
      Ok(_) -> False
      Error(_) -> True
    }
  })
  let state =
    sync_state.Head(
      ..head.state,
      snapshot: Some(Snapshot(snapshot_id, sequence, encoded_bytes)),
      replay_bytes: 0,
      pending_tombstone_cleanup: pending,
    )
  case publish(storage, vault, etag, VaultHead(..head, state:)) {
    Ok(_) -> Ok(sequence)
    Error(error) -> {
      clean_retired_object(storage, vault, head.generation, path)
      Error(error)
    }
  }
}

fn publish(
  storage: Storage,
  vault: String,
  etag: String,
  head: VaultHead,
) -> Result(Nil, SyncError) {
  storage.put_if_match(head_path(vault), etag, sync_codec.encode_head(head))
  |> result.map(fn(_) { Nil })
  |> result.map_error(Backend)
}

fn head_path(vault: String) -> String {
  "vaults/" <> vault <> "/head"
}

fn log_path(vault: String, sequence: Int) -> String {
  "vaults/" <> vault <> "/log/" <> int.to_string(sequence)
}

pub fn snapshot_path(vault: String, snapshot: String) -> String {
  "vaults/" <> vault <> "/snapshot/" <> snapshot
}
