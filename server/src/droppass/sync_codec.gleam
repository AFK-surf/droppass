//// Shared JSON wire and durable object formats for sync protocol version 1.

import droppass/sync_blob_store
import droppass/sync_state.{
  type BlobRef, type RetiredBlob, BlobRef, AwaitingSnapshot, ReclaimAfter, Deleting,
  type Candidate, type Head, type Mutation, type RecordKey, type Revision,
  type Snapshot, Blob, BlobObject, Candidate, Delete, Head, Inline, Metadata, Put, Revision,
  Snapshot,
}
import gleam/bit_array
import gleam/dict
import gleam/dynamic/decode.{type Decoder}
import gleam/json.{type Json}
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/string

pub type VaultHead {
  VaultHead(state: Head, bootstrap: BitArray, verifier: BitArray, generation: String)
}

pub type StoredHead {
  LiveHead(VaultHead)
  DeletedHead(verifier: BitArray, generation: String)
  VacantHead
}

pub type SnapshotRecord {
  SnapshotRecord(mutation: Mutation, operation: String, sequence: Int)
}

pub type SnapshotData {
  SnapshotData(
    through: Int,
    records: List(SnapshotRecord),
    tombstones: dict.Dict(String, Int),
  )
}

pub fn snapshot_json(snapshot: SnapshotData) -> Json {
  json.object([
    #("through", json.int(snapshot.through)),
    #(
      "records",
      json.array(snapshot.records, snapshot_record_json),
    ),
    #(
      "tombstones",
      json.object(
        list.map(dict.to_list(snapshot.tombstones), fn(row) {
          #(row.0, json.int(row.1))
        }),
      ),
    ),
  ])
}

pub fn snapshot_record_json(record: SnapshotRecord) -> Json {
  json.object([
    #("mutation", mutation_json(record.mutation)),
    #("operation", json.string(record.operation)),
    #("sequence", json.int(record.sequence)),
  ])
}

pub fn snapshot_data_decoder() -> Decoder(SnapshotData) {
  use through <- decode.field("through", decode.int)
  use records <- decode.field(
    "records",
    decode.list({
      use mutation <- decode.field("mutation", mutation_decoder())
      use operation <- decode.field("operation", decode.string)
      use sequence <- decode.field("sequence", decode.int)
      decode.success(SnapshotRecord(mutation, operation, sequence))
    }),
  )
  use tombstones <- decode.field(
    "tombstones",
    decode.dict(decode.string, decode.int),
  )
  decode.success(SnapshotData(through, records, tombstones))
}

pub fn encode_head(head: VaultHead) -> BitArray {
  let VaultHead(state, bootstrap, verifier, generation) = head
  json.object([
    #("profile", json.int(1)),
    #("bootstrap", encode_bytes(bootstrap)),
    #("verifier", encode_bytes(verifier)),
    #("generation", json.string(generation)),
    #("sequence", json.int(state.sequence)),
    #("last_operation", nullable(state.last_operation, json.string)),
    #("snapshot", nullable(state.snapshot, encode_snapshot)),
    #("replay_bytes", json.int(state.replay_bytes)),
    #("records", json.array(dict.to_list(state.records), encode_revision)),
    #("retired_blobs", json.array(dict.to_list(state.retired_blobs), encode_retired)),
    #("pending_tombstone_cleanup", json.array(dict.keys(state.pending_tombstone_cleanup), json.string)),
    #(
      "tombstones",
      json.object(
        list.map(dict.to_list(state.tombstones), fn(row) {
          #(row.0, json.int(row.1))
        }),
      ),
    ),
  ])
  |> bytes
}

pub fn decode_stored_head(raw: BitArray) -> Result(StoredHead, String) {
  use value <- result.try(
    bit_array.to_string(raw) |> result.replace_error("Invalid head bytes"),
  )
  let decoder = decode.one_of(deleted_head_decoder(), or: [
    vacant_head_decoder(),
    decode.map(head_decoder(), LiveHead),
  ])
  json.parse(value, decoder) |> result.replace_error("Invalid vault head")
}

fn head_decoder() -> Decoder(VaultHead) {
  use profile <- decode.field("profile", decode.int)
  use bootstrap <- decode.field("bootstrap", bytes_decoder())
  use verifier <- decode.field("verifier", bytes_decoder())
  use generation <- decode.field("generation", decode.string)
  use sequence <- decode.field("sequence", decode.int)
  use last_operation <- decode.field(
    "last_operation",
    decode.optional(decode.string),
  )
  use snapshot <- decode.field("snapshot", decode.optional(snapshot_decoder()))
  use replay_bytes <- decode.field("replay_bytes", decode.int)
  use records <- decode.field("records", decode.list(revision_decoder()))
  use tombstones <- decode.field(
    "tombstones",
    decode.dict(decode.string, decode.int),
  )
  use retired <- decode.optional_field("retired_blobs", [], decode.list(retired_decoder()))
  use pending <- decode.optional_field("pending_tombstone_cleanup", [], decode.list(decode.string))
  let state =
    Head(
      sequence,
      last_operation,
      snapshot,
      replay_bytes,
      dict.from_list(records),
      tombstones,
      dict.from_list(list.map(pending, fn(item) { #(item, Nil) })),
      dict.from_list(retired),
    )
  let decoded = VaultHead(state, bootstrap, verifier, generation)
  case
    profile == 1
    && dict.size(state.retired_blobs) == list.length(retired)
    && list.all(retired, fn(row) {
      valid_generation(row.0.item) && sync_blob_store.valid_digest(row.0.digest)
      && !dict.has_key(tombstones, row.0.item)
    })
    && list.all(pending, fn(item) { valid_generation(item) && dict.has_key(tombstones, item) })
    && valid_generation(generation)
    && sequence >= 0
    && replay_bytes >= 0
    && bit_array.byte_size(verifier) == 32
    && dict.size(state.records) == list.length(records)
  {
    True -> decode.success(decoded)
    False -> decode.failure(decoded, "vault head profile and required values")
  }
}

fn valid_generation(generation: String) -> Bool {
  string.length(generation) == 32
  && list.all(string.to_graphemes(generation), fn(char) {
    string.contains("0123456789abcdef", char)
  })
}

pub fn deleted_head(verifier: BitArray, generation: String) -> BitArray {
  json.object([
    #("deleted", encode_bytes(verifier)),
    #("generation", json.string(generation)),
  ])
  |> bytes
}

fn deleted_head_decoder() -> Decoder(StoredHead) {
  use verifier <- decode.field("deleted", bytes_decoder())
  use generation <- decode.field("generation", decode.string)
  let head = DeletedHead(verifier, generation)
  case bit_array.byte_size(verifier) == 32 && valid_generation(generation) {
    True -> decode.success(head)
    False -> decode.failure(head, "valid deletion marker")
  }
}

pub fn vacant_head(generation: String) -> BitArray {
  json.object([#("vacant", json.string(generation))]) |> bytes
}

fn vacant_head_decoder() -> Decoder(StoredHead) {
  use generation <- decode.field("vacant", decode.string)
  case valid_generation(generation) {
    True -> decode.success(VacantHead)
    False -> decode.failure(VacantHead, "valid vacant generation")
  }
}

pub fn stored_candidate(candidate: Candidate, generation: String) -> BitArray {
  json.object([#("generation", json.string(generation)), #("candidate", candidate_json(candidate))]) |> bytes
}

pub fn stored_candidate_decoder(expected: String) -> Decoder(Candidate) {
  use generation <- decode.field("generation", decode.string)
  use candidate <- decode.field("candidate", candidate_decoder())
  case generation == expected {
    True -> decode.success(candidate)
    False -> decode.failure(candidate, "active vault generation")
  }
}

pub fn candidate_json(candidate: Candidate) -> Json {
  json.object([
    #("predecessor", json.int(candidate.predecessor)),
    #("previous_operation", nullable(candidate.previous_operation, json.string)),
    #("operation", json.string(candidate.operation)),
    #("mutations", json.array(candidate.mutations, mutation_json)),
  ])
}

pub fn candidate_decoder() -> Decoder(Candidate) {
  use predecessor <- decode.field("predecessor", decode.int)
  use previous_operation <- decode.field(
    "previous_operation",
    decode.optional(decode.string),
  )
  use operation <- decode.field("operation", decode.string)
  use mutations <- decode.field("mutations", decode.list(mutation_decoder()))
  decode.success(Candidate(
    predecessor,
    previous_operation,
    operation,
    mutations,
  ))
}

pub fn mutation_json(mutation: Mutation) -> Json {
  case mutation {
    Delete(item) -> json.object([#("delete", json.string(item))])
    Put(key, timestamp, payload) -> {
      let value = case payload {
        Inline(ciphertext) -> #("ciphertext", encode_bytes(ciphertext))
        BlobObject(digest) -> #("blob", json.string(digest))
      }
      json.object([#("record", encode_key(key)), #("timestamp", json.int(timestamp)), value])
    }
  }
}

pub fn mutation_decoder() -> Decoder(Mutation) {
  use delete <- decode.optional_field(
    "delete",
    None,
    decode.optional(decode.string),
  )
  case delete {
    Some(item) -> decode.success(Delete(item))
    None -> {
      use key <- decode.field("record", key_decoder())
      use timestamp <- decode.field("timestamp", decode.int)
      case key {
        Metadata(_) -> {
          use ciphertext <- decode.field("ciphertext", bytes_decoder())
          decode.success(Put(key, timestamp, Inline(ciphertext)))
        }
        Blob(_, _) -> {
          use digest <- decode.field("blob", decode.string)
          decode.success(Put(key, timestamp, BlobObject(digest)))
        }
      }
    }
  }
}

fn encode_key(key: RecordKey) -> Json {
  let #(item, field) = case key {
    Metadata(item) -> #(item, None)
    Blob(item, field) -> #(item, Some(field))
  }
  json.object([
    #("item", json.string(item)),
    #("field", nullable(field, json.string)),
  ])
}

fn key_decoder() -> Decoder(RecordKey) {
  use item <- decode.field("item", decode.string)
  use field <- decode.field("field", decode.optional(decode.string))
  decode.success(case field {
    None -> Metadata(item)
    Some(field) -> Blob(item, field)
  })
}

fn encode_revision(entry: #(RecordKey, Revision)) -> Json {
  let #(key, Revision(timestamp, operation, sequence, digest)) = entry
  let extra = case digest {
    None -> []
    Some(d) -> [#("digest", json.string(d))]
  }
  json.object([
    #("record", encode_key(key)),
    #("timestamp", json.int(timestamp)),
    #("operation", json.string(operation)),
    #("sequence", json.int(sequence)),
    ..extra
  ])
}

fn revision_decoder() -> Decoder(#(RecordKey, Revision)) {
  use key <- decode.field("record", key_decoder())
  use timestamp <- decode.field("timestamp", decode.int)
  use operation <- decode.field("operation", decode.string)
  use sequence <- decode.field("sequence", decode.int)
  use digest <- decode.optional_field("digest", None, decode.optional(decode.string))
  let row = #(key, Revision(timestamp, operation, sequence, digest))
  case key, digest {
    _, None -> decode.success(row)
    Blob(_, _), Some(d) -> case sync_blob_store.valid_digest(d) {
      True -> decode.success(row)
      False -> decode.failure(row, "invalid digest")
    }
    Metadata(_), Some(_) -> decode.failure(row, "metadata cannot reference a blob")
  }
}

fn encode_retired(row: #(BlobRef, RetiredBlob)) -> Json {
  let #(ref, state) = row
  let fields = case state {
    AwaitingSnapshot(seq) -> [#("state", json.string("awaiting_snapshot")), #("sequence", json.int(seq))]
    ReclaimAfter(at) -> [#("state", json.string("reclaim_after")), #("unix_seconds", json.int(at))]
    Deleting -> [#("state", json.string("deleting"))]
  }
  json.object([#("item", json.string(ref.item)), #("digest", json.string(ref.digest)), ..fields])
}

fn retired_decoder() -> Decoder(#(BlobRef, RetiredBlob)) {
  use item <- decode.field("item", decode.string)
  use digest <- decode.field("digest", decode.string)
  use state <- decode.field("state", decode.string)
  use seq <- decode.optional_field("sequence", None, decode.optional(decode.int))
  use at <- decode.optional_field("unix_seconds", None, decode.optional(decode.int))
  let ref = BlobRef(item, digest)
  case state, seq, at {
    "awaiting_snapshot", Some(n), None if n >= 0 -> decode.success(#(ref, AwaitingSnapshot(n)))
    "reclaim_after", None, Some(t) if t >= 0 -> decode.success(#(ref, ReclaimAfter(t)))
    "deleting", None, None -> decode.success(#(ref, Deleting))
    _, _, _ -> decode.failure(#(ref, Deleting), "invalid retired blob")
  }
}

fn encode_snapshot(snapshot: Snapshot) -> Json {
  let Snapshot(key, through, encoded_bytes) = snapshot
  json.object([#("id", json.string(key)), #("through", json.int(through)),
    #("bytes", json.int(encoded_bytes))])
}

fn snapshot_decoder() -> Decoder(Snapshot) {
  use key <- decode.field("id", decode.string)
  use through <- decode.field("through", decode.int)
  use encoded_bytes <- decode.field("bytes", decode.int)
  decode.success(Snapshot(key, through, encoded_bytes))
}

pub fn encode_bytes(binary: BitArray) -> Json {
  json.string(bit_array.base64_encode(binary, True))
}

pub fn bytes_decoder() -> Decoder(BitArray) {
  use encoded <- decode.then(decode.string)
  case bit_array.base64_decode(encoded) {
    Ok(binary) -> decode.success(binary)
    Error(_) -> decode.failure(<<>>, "base64 ciphertext")
  }
}

pub fn bytes(value: Json) -> BitArray {
  value |> json.to_string |> bit_array.from_string
}

fn nullable(value: Option(a), encode: fn(a) -> Json) -> Json {
  case value {
    None -> json.null()
    Some(value) -> encode(value)
  }
}
