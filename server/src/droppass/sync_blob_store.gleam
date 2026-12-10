//// Paths are scoped to the record's item, so tombstones fence every digest.

import gleam/dict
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

pub fn delete_item(storage: Storage, vault: String, item: String) -> Nil {
  let prefix = "vaults/" <> vault <> "/blob/" <> item
  let _ =
    storage.list(prefix)
    |> result.map(fn(entries) {
      list.each(entries, fn(entry) {
        case entry.is_dir {
          True -> Nil
          False -> {
            let _ = storage.delete(entry.path)
            Nil
          }
        }
      })
    })
  Nil
}

pub fn delete_tombstoned(storage: Storage, vault: String, tombstones: dict.Dict(String, Int)) -> Nil {
  dict.keys(tombstones) |> list.each(delete_item(storage, vault, _))
}
