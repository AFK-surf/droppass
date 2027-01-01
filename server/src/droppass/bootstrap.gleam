//// Deterministic CBOR for the profile-3 vault bootstrap. Parse only the
//// wire schema used here, with shortest-form heads and no trailing data.

import gleam/bit_array
import gleam/crypto
import gleam/result
import gleam/string

const unsigned = 0

const byte_string = 2

const text_string = 3

const array = 4

pub fn valid(vault: String, bootstrap: BitArray) -> Bool {
  check(vault, bootstrap) == Ok(Nil)
}

/// Strip the encrypted `check` verification block from a validated profile-3
/// bootstrap so unauthenticated callers receive only public parameters:
/// `[3, id, salt, kdf, descriptor]`.
pub fn public(vault: String, bootstrap: BitArray) -> Result(BitArray, Nil) {
  use _ <- result.try(check(vault, bootstrap))
  let total = bit_array.byte_size(bootstrap)
  // Full layout: 0x86 (1) || [3, id, salt, kdf] || check (64) || descriptor (8448).
  let prefix_len = total - 1 - 64 - 8448
  case prefix_len > 0 {
    False -> Error(Nil)
    True ->
      case bootstrap {
        <<
          0x86,
          prefix:bytes-size(prefix_len),
          0x82,
          0x4c,
          _:bytes-size(12),
          0x58,
          0x30,
          _:bytes-size(48),
          descriptor:bytes-size(8448),
        >> -> Ok(<<0x85, prefix:bits, descriptor:bits>>)
        _ -> Error(Nil)
      }
  }
}

fn check(vault: String, bootstrap: BitArray) -> Result(Nil, Nil) {
  use rest <- result.try(expect(bootstrap, array, 6))
  use rest <- result.try(expect(rest, unsigned, 3))
  use #(id, rest) <- result.try(read_string(rest, text_string, 32))
  use _ <- result.try(case id == bit_array.from_string(vault) {
    True -> Ok(Nil)
    False -> Error(Nil)
  })
  use #(_, rest) <- result.try(read_string(rest, byte_string, 16))
  use rest <- result.try(expect(rest, array, 4))
  use rest <- result.try(bounded_uint(rest, 8192, 1_048_576))
  use rest <- result.try(bounded_uint(rest, 1, 32))
  use rest <- result.try(bounded_uint(rest, 1, 16))
  use rest <- result.try(expect(rest, unsigned, 32))
  use rest <- result.try(expect(rest, array, 2))
  use #(_, rest) <- result.try(read_string(rest, byte_string, 12))
  use #(_, rest) <- result.try(read_string(rest, byte_string, 48))
  use #(descriptor, rest) <- result.try(read_string(rest, byte_string, 8445))
  use _ <- result.try(empty(rest))
  use rest <- result.try(expect(descriptor, array, 3))
  use #(public_key, rest) <- result.try(read_string(rest, byte_string, 2592))
  let id =
    crypto.hash(crypto.Sha256, public_key)
    |> bit_array.base16_encode
    |> string.lowercase
    |> string.slice(0, 32)
  use _ <- result.try(case id == vault {
    True -> Ok(Nil)
    False -> Error(Nil)
  })
  use #(_, rest) <- result.try(read_string(rest, byte_string, 1216))
  use #(_, rest) <- result.try(read_string(rest, byte_string, 4627))
  empty(rest)
}

fn empty(bytes: BitArray) -> Result(Nil, Nil) {
  case bytes {
    <<>> -> Ok(Nil)
    _ -> Error(Nil)
  }
}

fn read_string(
  input: BitArray,
  kind: Int,
  length: Int,
) -> Result(#(BitArray, BitArray), Nil) {
  use rest <- result.try(expect(input, kind, length))
  case rest {
    <<value:bytes-size(length), rest:bytes>> -> Ok(#(value, rest))
    _ -> Error(Nil)
  }
}

fn expect(input: BitArray, kind: Int, value: Int) -> Result(BitArray, Nil) {
  case head(input) {
    Ok(#(actual_kind, actual_value, rest))
      if actual_kind == kind && actual_value == value
    -> Ok(rest)
    _ -> Error(Nil)
  }
}

fn bounded_uint(input: BitArray, low: Int, high: Int) -> Result(BitArray, Nil) {
  case head(input) {
    Ok(#(kind, value, rest))
      if kind == unsigned && value >= low && value <= high
    -> Ok(rest)
    _ -> Error(Nil)
  }
}

fn head(input: BitArray) -> Result(#(Int, Int, BitArray), Nil) {
  case input {
    <<kind:size(3), value:size(5), rest:bytes>> if value < 24 ->
      Ok(#(kind, value, rest))
    <<kind:size(3), 24:size(5), value, rest:bytes>> if value >= 24 ->
      Ok(#(kind, value, rest))
    <<kind:size(3), 25:size(5), value:size(16), rest:bytes>> if value > 255 ->
      Ok(#(kind, value, rest))
    <<kind:size(3), 26:size(5), value:size(32), rest:bytes>> if value > 65_535 ->
      Ok(#(kind, value, rest))
    _ -> Error(Nil)
  }
}
