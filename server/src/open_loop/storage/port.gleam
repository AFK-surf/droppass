//// Storage keys are relative to the configured root on every backend.

import gleam/list
import gleam/option.{type Option}
import gleam/result
import gleam/string

pub type Entry {
  Entry(
    path: String,
    is_dir: Bool,
    size: Int,
    etag: Option(String),
  )
}

pub type StoredObject {
  StoredObject(bytes: BitArray, etag: String)
}

pub type StorageError {
  NotFound
  PreconditionFailed
  InvalidPath(String)
  PermissionDenied
  ConnectionFailed(String)
  OutcomeUnknown(String)
  IoError(String)
  DigestMismatch
  InvalidBody
}

pub type WriteCondition {
  Match(String)
  Absent
}

pub type BlobInput {
  BlobChunk(data: BitArray, next: fn(Int) -> Result(BlobInput, Nil))
  BlobDone
}

pub type BlobStream {
  BlobStream(next: fn() -> Result(Option(BitArray), Nil), close: fn() -> Nil)
}

pub type Storage {
  Storage(
    mode: String,
    list: fn(String) -> Result(List(Entry), StorageError),
    read_object: fn(String) -> Result(StoredObject, StorageError),
    put_if_match: fn(String, String, BitArray) -> Result(String, StorageError),
    put_if_none_match: fn(String, BitArray) -> Result(String, StorageError),
    delete: fn(String) -> Result(Nil, StorageError),
    stat: fn(String) -> Result(Nil, StorageError),
    upload: fn(String, Int, String, fn(Int) -> Result(BlobInput, Nil)) ->
      Result(Nil, StorageError),
    download: fn(String) -> Result(BlobStream, StorageError),
    test_connection: fn() -> Result(String, StorageError),
  )
}

/// A backend's conditional reader returns None only when it verified the ETag.
pub fn new(
  mode mode: String,
  list list: fn(String) -> Result(List(Entry), StorageError),
  read read: fn(String) -> Result(StoredObject, StorageError),
  write write: fn(String, WriteCondition, BitArray) ->
    Result(String, StorageError),
  delete delete: fn(String) -> Result(Nil, StorageError),
  stat stat: fn(String) -> Result(Nil, StorageError),
  upload upload: fn(String, Int, String, fn(Int) -> Result(BlobInput, Nil)) ->
    Result(Nil, StorageError),
  download download: fn(String) -> Result(BlobStream, StorageError),
  test_connection test_connection: fn() -> Result(String, StorageError),
) -> Storage {
  let put = fn(path, condition, bytes) {
    use _ <- result.try(validate(path))
    write(path, condition, bytes)
  }
  Storage(
    mode:,
    list:,
    read_object: fn(path) {
      use _ <- result.try(validate(path))
      read(path)
    },
    put_if_match: fn(path, etag, bytes) { put(path, Match(etag), bytes) },
    put_if_none_match: fn(path, bytes) { put(path, Absent, bytes) },
    delete: fn(path) {
      use _ <- result.try(validate(path))
      // Cleanup is idempotent, including an already absent object.
      case delete(path) {
        Error(NotFound) -> Ok(Nil)
        other -> other
      }
    },
    stat: fn(path) {
      use _ <- result.try(validate(path))
      stat(path)
    },
    upload: fn(path, length, digest, read) {
      use _ <- result.try(validate(path))
      upload(path, length, digest, read)
    },
    download: fn(path) {
      use _ <- result.try(validate(path))
      download(path)
    },
    test_connection:,
  )
}

pub fn validate(path: String) -> Result(Nil, StorageError) {
  case
    string.contains(path, "\\")
    || string.contains(path, "\u{0000}")
    || list.any(string.split(path, "/"), fn(segment) {
      segment == "" || segment == "." || segment == ".."
    })
  {
    True -> Error(InvalidPath(path))
    False -> Ok(Nil)
  }
}

pub fn temporary(name: String) -> Bool {
  string.ends_with(name, ".tmp") || string.contains(name, ".tmp.")
}
