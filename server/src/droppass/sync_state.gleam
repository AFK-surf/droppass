//// The committed state of one vault. Record contents remain encrypted.
//// This module never performs I/O so writers and helpers run the same transition.

import gleam/dict.{type Dict}
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/order
import gleam/result
import gleam/string

pub type RecordKey {
  Metadata(item: String)
  Blob(item: String, field: String)
}

pub type Payload {
  Inline(BitArray)
  BlobObject(String)
}

pub type Mutation {
  Put(key: RecordKey, timestamp: Int, payload: Payload)
  Delete(item: String)
}

pub type BlobRef {
  BlobRef(item: String, digest: String)
}

pub type RetiredBlob {
  AwaitingSnapshot(sequence: Int)
  ReclaimAfter(unix_seconds: Int)
  Deleting
}

pub type Revision {
  Revision(timestamp: Int, operation: String, sequence: Int, digest: Option(String))
}

pub type Snapshot {
  Snapshot(key: String, through: Int, encoded_bytes: Int)
}

pub type Head {
  Head(
    sequence: Int,
    last_operation: Option(String),
    snapshot: Option(Snapshot),
    replay_bytes: Int,
    records: Dict(RecordKey, Revision),
    tombstones: Dict(String, Int),
    pending_tombstone_cleanup: Dict(String, Nil),
    retired_blobs: Dict(BlobRef, RetiredBlob),
  )
}

pub type Candidate {
  Candidate(
    predecessor: Int,
    previous_operation: Option(String),
    operation: String,
    mutations: List(Mutation),
  )
}

pub type Conflict {
  StalePredecessor
  Tombstoned(String)
  EmptyOperation
  DuplicateMutation
  BlobDeleting
}

pub fn empty() -> Head {
  Head(0, None, None, 0, dict.new(), dict.new(), dict.new(), dict.new())
}

pub fn snapshot_due(head: Head) -> Bool {
  let checkpoint_bytes = case head.snapshot {
    Some(snapshot) -> snapshot.encoded_bytes
    None -> 0
  }
  head.replay_bytes > checkpoint_bytes
}

pub fn append(head: Head, candidate: Candidate, encoded_bytes: Int) -> Result(Head, Conflict) {
  case
    candidate.predecessor == head.sequence
    && candidate.previous_operation == head.last_operation
  {
    False -> Error(StalePredecessor)
    True -> {
      case candidate.operation == "" || list.is_empty(candidate.mutations) {
        True -> Error(EmptyOperation)
        False -> {
          use _ <- result.try(validate_deletions(candidate.mutations))
          let sequence = head.sequence + 1
          let next =
            Head(..head, sequence:, last_operation: Some(candidate.operation),
              replay_bytes: head.replay_bytes + encoded_bytes)
          apply_mutations(
            candidate.mutations,
            next,
            candidate.operation,
            dict.new(),
            dict.new(),
          )
        }
      }
    }
  }
}

fn validate_deletions(mutations: List(Mutation)) -> Result(Nil, Conflict) {
  let deleted =
    list.fold(mutations, dict.new(), fn(deleted, mutation) {
      case mutation {
        Delete(item) -> dict.insert(deleted, item, Nil)
        Put(_, _, _) -> deleted
      }
    })
  list.try_fold(mutations, Nil, fn(_, mutation) {
    case mutation {
      Put(key, _, _) -> {
        let item = item_id(key)
        case dict.has_key(deleted, item) {
          True -> Error(Tombstoned(item))
          False -> Ok(Nil)
        }
      }
      Delete(_) -> Ok(Nil)
    }
  })
}

fn apply_mutations(
  mutations: List(Mutation),
  head: Head,
  operation: String,
  puts: Dict(RecordKey, Nil),
  deletes: Dict(String, Nil),
) -> Result(Head, Conflict) {
  case mutations {
    [] -> {
      // Resolve shared digests against the final winners once per batch.
      case dict.size(head.retired_blobs) {
        0 -> Ok(head)
        _ -> {
          let live = live_blob_digests(head.records)
          Ok(Head(..head, retired_blobs: dict.filter(head.retired_blobs, fn(ref, _) {
            !dict.has_key(live, ref)
          })))
        }
      }
    }
    [Put(key, timestamp, payload), ..rest] -> {
      let item = item_id(key)
      case dict.has_key(head.tombstones, item), dict.has_key(puts, key) {
        True, _ -> Error(Tombstoned(item))
        _, True -> Error(DuplicateMutation)
        False, False -> {
          let digest = case payload {
            Inline(_) -> None
            BlobObject(value) -> Some(value)
          }
          use _ <- result.try(case digest {
            Some(value) -> case dict.get(head.retired_blobs, BlobRef(item, value)) {
              Ok(Deleting) -> Error(BlobDeleting)
              _ -> Ok(Nil)
            }
            None -> Ok(Nil)
          })
          let revision = Revision(timestamp, operation, head.sequence, digest)
          let #(records, loser) = case dict.get(head.records, key) {
            Ok(previous) ->
              case wins(revision, previous) {
                True -> #(dict.insert(head.records, key, revision), previous.digest)
                False -> #(head.records, digest)
              }
            Error(_) -> #(dict.insert(head.records, key, revision), None)
          }
          let retired_blobs = case loser {
            None -> head.retired_blobs
            Some(value) -> dict.insert(head.retired_blobs, BlobRef(item, value), AwaitingSnapshot(head.sequence))
          }
          apply_mutations(
            rest,
            Head(..head, records:, retired_blobs:),
            operation,
            dict.insert(puts, key, Nil),
            deletes,
          )
        }
      }
    }
    [Delete(item), ..rest] -> {
      case dict.has_key(deletes, item) {
        True -> Error(DuplicateMutation)
        False -> {
          let records =
            dict.filter(head.records, fn(key, _) { item_id(key) != item })
          let tombstones = dict.insert(head.tombstones, item, head.sequence)
          apply_mutations(
            rest,
            Head(..head, records:, tombstones:,
              retired_blobs: dict.filter(head.retired_blobs, fn(ref, _) { ref.item != item }),
              pending_tombstone_cleanup: dict.insert(head.pending_tombstone_cleanup, item, Nil)),
            operation,
            puts,
            dict.insert(deletes, item, Nil),
          )
        }
      }
    }
  }
}

fn item_id(key: RecordKey) -> String {
  case key {
    Metadata(item) | Blob(item, _) -> item
  }
}

fn wins(candidate: Revision, current: Revision) -> Bool {
  case candidate.timestamp == current.timestamp {
    False -> candidate.timestamp > current.timestamp
    True -> string.compare(candidate.operation, current.operation) == order.Gt
  }
}

pub fn live_blob_digests(records: Dict(RecordKey, Revision)) -> Dict(BlobRef, Nil) {
  dict.fold(records, dict.new(), fn(live, key, revision) {
    case key, revision.digest {
      Blob(item, _), Some(value) -> dict.insert(live, BlobRef(item, value), Nil)
      _, _ -> live
    }
  })
}

pub fn has_awaiting_snapshot_blobs(head: Head) -> Bool {
  list.any(dict.values(head.retired_blobs), fn(state) {
    case state {
      AwaitingSnapshot(_) -> True
      _ -> False
    }
  })
}

pub fn has_due_reclaim(head: Head, now: Int) -> Bool {
  list.any(dict.values(head.retired_blobs), fn(state) {
    case state {
      Deleting -> True
      ReclaimAfter(at) -> at <= now
      _ -> False
    }
  })
}

pub fn next_reclaim_at(head: Head) -> Option(Int) {
  dict.fold(head.retired_blobs, None, fn(next, _, state) {
    case state, next {
      ReclaimAfter(at), Some(t) if t <= at -> next
      ReclaimAfter(at), _ -> Some(at)
      _, _ -> next
    }
  })
}

pub fn maintenance_due(head: Head) -> Bool {
  snapshot_due(head) || dict.size(head.retired_blobs) > 0
}
