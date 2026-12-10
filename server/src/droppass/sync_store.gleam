//// The head ETag is the only publication fence. A log object may exist before
//// publication, but readers never follow a sequence beyond the captured head.

import droppass/sync_blob_store
import droppass/sync_codec.{
  type SnapshotData, type VaultHead, SnapshotData, SnapshotRecord, VaultHead,
}
import droppass/sync_state.{
  type Candidate, type Conflict, type Mutation, Candidate, Snapshot,
}
import gleam/bit_array
import gleam/dict
import gleam/int
import gleam/json
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import open_loop/storage/port.{type Storage, type StorageError}


pub type SyncError {
  Backend(StorageError)
  InvalidObject(String)
  Conflict(Conflict)
  InvalidCursor
  MissingBlob
  ReusedOperation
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

pub fn pull(storage: Storage, vault: String, after: Int) -> Result(Pull, SyncError) {
  use #(head, _) <- result.try(read_head(storage, vault))
  let committed = head.state.sequence
  case after < 0 || after > committed {
    True -> Error(InvalidCursor)
    False if after == committed -> Ok(Pull(committed, after, None, []))
    False ->
      case head.state.snapshot {
        Some(Snapshot(id, through, _)) if after < through -> {
          use object <- result.try(
            storage.read_object(snapshot_path(vault, id))
            |> result.map_error(Backend),
          )
          use text <- result.try(
            bit_array.to_string(object.bytes)
            |> result.replace_error(InvalidObject("invalid snapshot bytes")),
          )
          use snapshot <- result.map(
            json.parse(text, sync_codec.snapshot_data_decoder())
            |> result.replace_error(InvalidObject("invalid snapshot")),
          )
          Pull(committed, through, Some(snapshot), [])
        }
        _ -> {
          let next = after + 1
          use candidate <- result.map(read_candidate(storage, vault, next))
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
  storage.put_if_none_match(
    head_path(vault),
    sync_codec.encode_head(VaultHead(sync_state.empty(), bootstrap, verifier)),
  )
  |> result.map(fn(_) { Nil })
  |> result.map_error(Backend)
}

pub fn read_head(
  storage: Storage,
  vault: String,
) -> Result(#(VaultHead, String), SyncError) {
  use object <- result.try(
    storage.read_object(head_path(vault)) |> result.map_error(Backend),
  )
  use head <- result.map(
    sync_codec.decode_head(object.bytes) |> result.map_error(InvalidObject),
  )
  #(head, object.etag)
}

pub fn append(
  storage: Storage,
  vault: String,
  after: Int,
  operation: String,
  mutations: List(Mutation),
  notified: fn(Int, Bool) -> Nil,
) -> Result(Appended, SyncError) {
  use #(head, etag) <- result.try(read_head(storage, vault))
  use existing <- result.try(find_operation(
    storage,
    vault,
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
      let encoded = sync_codec.candidate_json(candidate) |> sync_codec.bytes
      use next <- result.try(
        sync_state.append(head.state, candidate, bit_array.byte_size(encoded))
        |> result.map_error(Conflict),
      )
      use _ <- result.try(validate_blob_links(storage, vault, mutations))
      let sequence = next.sequence
      let key = log_path(vault, sequence)
      case storage.put_if_none_match(key, encoded) {
        Ok(_) -> {
          case
            publish(storage, vault, etag, VaultHead(..head, state: next))
          {
            Ok(_) -> {
              notified(sequence, sync_state.snapshot_due(next))
              delete_committed_blobs(storage, vault, mutations)
              Ok(Appended(sequence, sequence))
            }
            Error(Backend(port.PreconditionFailed)) ->
              append(
                storage,
                vault,
                after,
                operation,
                mutations,
                notified,
              )
            Error(error) -> Error(error)
          }
        }
        Error(port.PreconditionFailed) -> {
          // The reserved sequence has one immutable candidate. A helper
          // applies exactly the same transition as its original writer.
          use #(reserved, encoded_bytes) <- result.try(read_sized_candidate(
            storage,
            vault,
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
              delete_committed_blobs(storage, vault, reserved.mutations)
              append(
                storage,
                vault,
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

fn find_operation(
  storage: Storage,
  vault: String,
  after: Int,
  through: Int,
  operation: String,
  mutations: List(Mutation),
) -> Result(Option(Int), SyncError) {
  case after < 0 || after > through {
    True -> Error(InvalidCursor)
    False ->
      find_committed(storage, vault, after + 1, through, operation, mutations)
  }
}

fn find_committed(
  storage: Storage,
  vault: String,
  sequence: Int,
  through: Int,
  operation: String,
  mutations: List(Mutation),
) -> Result(Option(Int), SyncError) {
  case sequence > through {
    True -> Ok(None)
    False -> {
      use committed <- result.try(read_candidate(storage, vault, sequence))
      case committed.operation == operation, committed.mutations == mutations {
        True, True -> Ok(Some(sequence))
        True, False -> Error(ReusedOperation)
        False, _ ->
          find_committed(
            storage,
            vault,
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
  vault: String,
  sequence: Int,
) -> Result(Candidate, SyncError) {
  read_sized_candidate(storage, vault, sequence) |> result.map(fn(row) { row.0 })
}

fn read_sized_candidate(
  storage: Storage,
  vault: String,
  sequence: Int,
) -> Result(#(Candidate, Int), SyncError) {
  use object <- result.try(
    storage.read_object(log_path(vault, sequence)) |> result.map_error(Backend),
  )
  use text <- result.try(
    bit_array.to_string(object.bytes)
    |> result.replace_error(InvalidObject("invalid log encoding")),
  )
  use candidate <- result.try(
    json.parse(text, sync_codec.candidate_decoder())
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
      sync_state.Delete(item) -> sync_blob_store.delete_item(storage, vault, item)
      _ -> Nil
    }
  })
}

pub fn compact(storage: Storage, vault: String, snapshot_id: String) -> Result(Int, SyncError) {
  use #(head, etag) <- result.try(read_head(storage, vault))
  compact_head(storage, vault, snapshot_id, head, etag, False)
}

pub fn compact_if_due(storage: Storage, vault: String, snapshot_id: String) -> Result(Int, SyncError) {
  use #(head, etag) <- result.try(read_head(storage, vault))
  case sync_state.snapshot_due(head.state) {
    True -> compact_head(storage, vault, snapshot_id, head, etag, True)
    False -> Ok(head.state.sequence)
  }
}

fn compact_head(
  storage: Storage, vault: String, snapshot_id: String, head: VaultHead,
  etag: String, only_if_smaller: Bool,
) -> Result(Int, SyncError) {
  let sequence = head.state.sequence
  let references =
    list.group(dict.to_list(head.state.records), fn(row) { row.1.sequence })
  use entries <- result.try(
    list.try_fold(dict.to_list(references), [], fn(found, group) {
      use source <- result.try(read_candidate(storage, vault, group.0))
      let wanted = dict.from_list(group.1)
      let entries =
        list.filter(source.mutations, fn(mutation) {
          case mutation {
            sync_state.Put(key, _, _) -> dict.has_key(wanted, key)
            sync_state.Delete(_) -> False
          }
        })
      case list.length(entries) == dict.size(wanted) {
        True -> {
          let versioned =
            list.map(entries, fn(entry) {
              SnapshotRecord(entry, source.operation, group.0)
            })
          Ok(list.append(found, versioned))
        }
        False -> Error(InvalidObject("a committed revision is missing"))
      }
    }),
  )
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
  use _ <- result.try(
    storage.put_if_none_match(snapshot_path(vault, snapshot_id), object)
    |> result.map_error(Backend),
  )
  let state =
    sync_state.Head(
      ..head.state,
      snapshot: Some(Snapshot(snapshot_id, sequence, encoded_bytes)),
      replay_bytes: 0,
    )
  use _ <- result.map(publish(storage, vault, etag, VaultHead(..head, state:)))
  sync_blob_store.delete_tombstoned(storage, vault, state.tombstones)
  sequence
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
