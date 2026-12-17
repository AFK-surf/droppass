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

pub type Revision {
  Revision(timestamp: Int, operation: String, sequence: Int)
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
}

pub fn empty() -> Head {
  Head(0, None, None, 0, dict.new(), dict.new(), dict.new())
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
    [] -> Ok(head)
    [Put(key, timestamp, _), ..rest] -> {
      let item = item_id(key)
      case dict.has_key(head.tombstones, item), dict.has_key(puts, key) {
        True, _ -> Error(Tombstoned(item))
        _, True -> Error(DuplicateMutation)
        False, False -> {
          let revision = Revision(timestamp, operation, head.sequence)
          let records = case dict.get(head.records, key) {
            Ok(previous) ->
              case wins(revision, previous) {
                True -> dict.insert(head.records, key, revision)
                False -> head.records
              }
            Error(_) -> dict.insert(head.records, key, revision)
          }
          apply_mutations(
            rest,
            Head(..head, records:),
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
