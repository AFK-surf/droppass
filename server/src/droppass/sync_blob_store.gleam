//// Paths are scoped to the record's item, so tombstones fence every digest.

import gleam/list
import gleam/result
import gleam/string
import open_loop/storage/port.{type Storage}

pub fn object_path(vault: String, item: String, digest: String) -> String {
  "vaults/" <> vault <> "/blob/" <> item <> "/" <> digest
}

pub fn valid_digest(digest: String) -> Bool {
  string.length(digest) == 64
  && list.all(string.to_graphemes(digest), fn(char) {
    string.contains("0123456789abcdef", char)
  })
}

pub fn delete_item(
  storage: Storage,
  vault: String,
  item: String,
) -> Result(Nil, port.StorageError) {
  let prefix = "vaults/" <> vault <> "/blob/" <> item
  use entries <- result.try(storage.list(prefix))
  list.try_fold(entries, Nil, fn(_, entry) {
    case entry.is_dir {
      True -> Error(port.IoError("unexpected directory in item blobs"))
      False -> storage.delete(entry.path)
    }
  })
}
