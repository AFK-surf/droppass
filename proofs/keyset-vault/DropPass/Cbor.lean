import DropPass.Basic
open Pt.cbor PionLean.Sem
open Aeneas.Std hiding Str

/-!
The definite-length unsigned/text/byte string fragment of deterministic CBOR used for AAD.
Headers include the major type. Extended arguments use 1, 2, 4 or 8 big-endian
octets. The cancellation lemmas work for arbitrary following bytes.
-/

namespace DropPass

def octet (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

theorem octet_mod (n : Nat) : (octet n).val = n % 256 := by
  rfl

def bigEndian : Nat → Nat → List U8
  | 0, _ => []
  | w + 1, n => bigEndian w (n / 256) ++ [octet n]

theorem bigEndian_cancel (w a b : Nat) (xs ys : List U8)
    (ha : a < 256 ^ w) (hb : b < 256 ^ w)
    (eq : bigEndian w a ++ xs = bigEndian w b ++ ys) : a = b ∧ xs = ys := by
  induction w generalizing a b xs ys with
  | zero =>
    simp only [bigEndian, List.nil_append] at eq
    simp only [pow_zero] at ha hb
    exact ⟨by omega, eq⟩
  | succ w ih =>
    rw [pow_succ] at ha hb
    simp only [bigEndian, List.append_assoc, List.singleton_append] at eq
    obtain ⟨hi, tail⟩ := ih _ _ _ _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr ha)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr hb) eq
    obtain ⟨lo, rest⟩ := List.cons.inj tail
    have m := congrArg (fun x : U8 => x.val) lo
    simp only [octet_mod] at m
    exact ⟨by omega, rest⟩

def additionalInfo (n : Nat) : Nat :=
  if n < 24 then n else if n < 256 then 24 else if n < 65536 then 25
  else if n < 4294967296 then 26 else 27

def width : Nat → Nat
  | 24 => 1
  | 25 => 2
  | 26 => 4
  | 27 => 8
  | _ => 0

def cborHead (major n : Nat) : List U8 :=
  octet (32 * major + additionalInfo n) :: bigEndian (width (additionalInfo n)) n

theorem info_cases (n : Nat) (bound : n < 2^64) :
    additionalInfo n < 28 ∧
      (additionalInfo n < 24 → n = additionalInfo n) ∧
      (24 ≤ additionalInfo n → n < 256 ^ width (additionalInfo n)) := by
  unfold additionalInfo
  split_ifs <;> simp [width] <;> omega

theorem cborHead_cancel (major a b : Nat) (xs ys : List U8)
    (tag : major < 8) (ha : a < 2^64) (hb : b < 2^64)
    (eq : cborHead major a ++ xs = cborHead major b ++ ys) :
    a = b ∧ xs = ys := by
  obtain ⟨ia, smallA, bigA⟩ := info_cases a ha
  obtain ⟨ib, smallB, bigB⟩ := info_cases b hb
  simp only [cborHead, List.cons_append] at eq
  obtain ⟨first, rest⟩ := List.cons.inj eq
  have firstVal := congrArg (fun x : U8 => x.val) first
  simp only [octet_mod] at firstVal
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at firstVal
  have code : additionalInfo a = additionalInfo b := by omega
  by_cases small : additionalInfo a < 24
  · have ab := (smallA small).trans (code.trans (smallB (by omega)).symm)
    subst b
    exact ⟨rfl, List.append_cancel_left rest⟩
  · rw [code] at rest
    exact bigEndian_cancel _ _ _ _ _ (code ▸ bigA (by omega)) (bigB (by omega)) rest

def cborUInt (n : U64) (xs : List U8) := cborHead 0 n.val ++ xs
def cborText (s : Str) (xs : List U8) := cborHead 3 s.bytes.length ++ (s.bytes ++ xs)

theorem cborUInt_cancel {a b : U64} {xs ys : List U8}
    (h : cborUInt a xs = cborUInt b ys) : a = b ∧ xs = ys := by
  obtain ⟨eq, tail⟩ := cborHead_cancel 0 a.val b.val xs ys (by decide) a.bv.isLt b.bv.isLt h
  exact ⟨value_eq.mp eq, tail⟩

theorem cborText_cancel {a b : Str} {xs ys : List U8}
    (ha : a.bytes.length < 2^64) (hb : b.bytes.length < 2^64)
    (h : cborText a xs = cborText b ys) : a = b ∧ xs = ys := by
  obtain ⟨len, suffix⟩ := cborHead_cancel 3 _ _ _ _ (by decide) ha hb h
  obtain ⟨eq, rest⟩ := List.append_inj suffix len
  exact ⟨Str.ext eq, rest⟩

def cborBytes (data : List U8) (tail : List U8) := cborHead 2 data.length ++ (data ++ tail)

theorem cborBytes_cancel {a b xs ys : List U8}
    (ha : a.length < 2^64) (hb : b.length < 2^64)
    (h : cborBytes a xs = cborBytes b ys) : a = b ∧ xs = ys := by
  obtain ⟨len, suffix⟩ := cborHead_cancel 2 _ _ _ _ (by decide) ha hb h
  exact List.append_inj suffix len

/-- Resolve byte strings against the input heap snapshot. -/
def cborAtoms (bytes : Addr → List U8) : List CborValue → Option (List U8)
  | [] => some []
  | .Unsigned n :: rest => (cborAtoms bytes rest).map (cborUInt n)
  | .Text s :: rest => (cborAtoms bytes rest).map (cborText s)
  | .Bytes a :: rest => (cborAtoms bytes rest).map (cborBytes (bytes a))
  | _ => none

def cborArray (bytes : Addr → List U8) (fields : List CborValue) : Option (List U8) :=
  (cborAtoms bytes fields).map (cborHead 4 fields.length ++ ·)

end DropPass
