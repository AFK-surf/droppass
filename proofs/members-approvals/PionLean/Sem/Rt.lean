/-
The Lean side of what extracted code uses besides `PionM` itself: strings as byte
sequences, untyped addresses of heap objects, and the builtin operations on containers.

A container is one heap cell that holds its whole content, so two accesses to different
elements of one array from two threads count as a race. An operation this file does not
define for some arguments is stuck there (`ubM`), never a made-up result.
-/

import PionLean.Sem.Extract
import PionLean.Sem.Tactics

noncomputable section

namespace PionLean.Sem

open Aeneas.Data.Coinductive

/-! ## Values -/

abbrev Byte := Aeneas.Std.U8

/-- A Pion `String` (and `StrView`): any bytes, not only valid UTF-8. -/
@[ext] structure Str where
  bytes : List Byte
  deriving DecidableEq, Inhabited

def Str.lit (s : String) : Str := ⟨Pion.StringBuilder.bytesOfString s⟩

/-- For panic messages: one character per byte, up to a NUL, where C's `%s` ends. -/
def Str.show (s : Str) : String :=
  String.ofList ((s.bytes.map fun b => Char.ofNat b.bv.toNat).takeWhile (· ≠ '\x00'))

instance : Codec Str where
  encode s := Codec.encode s.bytes
  decode v := (Codec.decode v).map Str.mk
  decode_encode s := by simp [Codec.decode_encode]

/-- The `n` numbers of a long table, the first one in the lowest bits of `t`: one number of any
    size costs Lean less than a list literal of a thousand elements. -/
def Rt.words (ty : Aeneas.Std.UScalarTy) (n t : Nat) : List (Aeneas.Std.UScalar ty) :=
  (List.range n).map fun i => ⟨BitVec.ofNat _ (t >>> (ty.numBits * i))⟩
def Rt.swords (ty : Aeneas.Std.IScalarTy) (n t : Nat) : List (Aeneas.Std.IScalar ty) :=
  (List.range n).map fun i => ⟨BitVec.ofNat _ (t >>> (ty.numBits * i))⟩

@[simp] theorem Rt.words_length (ty n t) : (Rt.words ty n t).length = n := by simp [Rt.words]
@[simp] theorem Rt.swords_length (ty n t) : (Rt.swords ty n t).length = n := by simp [Rt.swords]
theorem Rt.words_getElem (ty : Aeneas.Std.UScalarTy) (n t i : Nat) (h) :
    (Rt.words ty n t)[i]'h = ⟨BitVec.ofNat _ (t >>> (ty.numBits * i))⟩ := by simp [Rt.words]
theorem Rt.swords_getElem (ty : Aeneas.Std.IScalarTy) (n t i : Nat) (h) :
    (Rt.swords ty n t)[i]'h = ⟨BitVec.ofNat _ (t >>> (ty.numBits * i))⟩ := by simp [Rt.swords]

/-- The address of a heap object. What it points to is not in the type, so that types that
    refer to each other through the heap need no recursion; `Obj`, `Arr` and `Dict` say it
    in signatures. -/
structure Addr where
  loc : Loc
  deriving DecidableEq, Inhabited

abbrev Addr.ref (a : Addr) (α : Type) : Ref α := ⟨a.loc⟩

/-- A struct with a `mut` field: the cell holds an `α`. -/
abbrev Obj (_ : Type) : Type := Addr
/-- `Array[α]` or `FixedArray[α]`: the cell holds a `List α`. -/
abbrev Arr (_ : Type) : Type := Addr
/-- `Map[κ, ν]`: the cell holds a `List (κ × ν)` with distinct keys. -/
abbrev Dict (_ _ : Type) : Type := Addr

/-- The type of a part that has no value: nothing says what the error of `Ok(1)` would be. -/
inductive Rt.Nothing : Type

instance : Codec Rt.Nothing := ⟨nofun, fun _ => none, nofun, _, fun _ _ h => h⟩

/-- An `α` is a `β` too, since they differ only where `α` has `Rt.Nothing`: `let r = Ok(1)` can be
used as results with different errors. -/
class Widen (α β : Type) where
  widen : α → β

attribute [reducible] Widen.widen

@[reducible] instance : Widen α α := ⟨id⟩
@[reducible] instance : Widen Rt.Nothing β := ⟨nofun⟩
@[reducible] instance [Widen α β] : Widen (Option α) (Option β) := ⟨Option.map Widen.widen⟩
@[reducible] instance [Widen α β] : Widen (List α) (List β) := ⟨List.map Widen.widen⟩
@[reducible] instance [Widen α β] [Widen γ δ] : Widen (α × γ) (β × δ) :=
  ⟨Prod.map Widen.widen Widen.widen⟩
@[reducible] instance [Widen α β] [Widen γ δ] : Widen (α ⊕ γ) (β ⊕ δ) :=
  ⟨Sum.map Widen.widen Widen.widen⟩
@[reducible] instance (a : α) [Widen α β] : CoeDep α a β := ⟨Widen.widen a⟩

instance : Codec Addr where
  encode a := .loc a.loc
  decode | .loc l => some ⟨l⟩ | _ => none
  decode_encode _ := rfl

/-- `Float` by its bits. -/
structure Flt where
  bits : Aeneas.Std.U32
  deriving DecidableEq, Inhabited

instance : Codec Flt where
  encode x := .ctor "Float" 0 [.bits 32 x.bits.bv]
  decode | .ctor "Float" 0 [.bits 32 b] => some ⟨⟨b⟩⟩ | _ => none
  decode_encode _ := rfl

/-- A raw C pointer. -/
structure Ptr where
  v : Val

instance : Codec Ptr where
  encode p := p.v
  decode v := some ⟨v⟩
  decode_encode _ := rfl

/-- Of an address that a number was made into nothing is known. -/
instance : Inhabited Ptr := ⟨⟨.ctor "null" 0 []⟩⟩
instance : Inhabited Pion.Double := ⟨⟨0#u64⟩⟩

/-- A `dyn Trait` value: the implementation and the object. -/
structure Dyn where
  impl : ClosVal
  obj : Val

instance : Codec Dyn where
  encode d := .ctor "dyn" 0 [Codec.encode d.impl, d.obj]
  decode | .ctor _ _ [.clos i e, o] => some ⟨⟨i, e⟩, o⟩ | _ => none
  decode_encode _ := rfl

/-! ## Equality of values -/

mutual
def Val.beq : Val → Val → Bool
  | .unit, .unit => true
  | .bits w a, .bits v b => w == v && a.toNat == b.toNat
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .loc a, .loc b => a == b
  | .arr a, .arr b => Val.beqList a b
  | .ctor t i a, .ctor u j b => t == u && i == j && Val.beqList a b
  | .clos i a, .clos j b => i == j && Val.beqList a b
  | _, _ => false
def Val.beqList : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => Val.beq x y && Val.beqList xs ys
  | _, _ => false
end

mutual
theorem Val.beq_iff : (a b : Val) → (Val.beq a b = true ↔ a = b)
  | .arr a, b => by
    cases b <;> simp [Val.beq]
    exact Val.beqList_iff a _
  | .ctor t i a, b => by
    cases b <;> simp [Val.beq, and_assoc]
    intro _ _; exact Val.beqList_iff a _
  | .clos i a, b => by
    cases b <;> simp [Val.beq]
    intro _; exact Val.beqList_iff a _
  | .bits w a, b => by
    cases b <;> simp [Val.beq]
    rintro rfl; simp [BitVec.toNat_inj]
  | .unit, b | .bool _, b | .str _, b | .loc _, b => by cases b <;> simp [Val.beq]
theorem Val.beqList_iff : (a b : List Val) → (Val.beqList a b = true ↔ a = b)
  | [], b => by cases b <;> simp [Val.beqList]
  | x :: xs, b => by cases b <;> simp [Val.beqList, Val.beq_iff x, Val.beqList_iff xs]
end

/-! ### Equality of map keys

As `==`, but for the floating-point numbers in them, which are equal as numbers: `NaN` is not equal to
itself, and `0.0` is equal to `-0.0`. -/

/-- The order of `Double` and `Float` is that of their bits as a number with a sign: `inf` is that
of infinity, above which is no number, and both zeros are `0`. -/
def Rt.fpKey (sign inf bits : Nat) : Option Int :=
  let m := bits % sign
  if inf < m then none else some (if bits < sign then (m : Int) else -(m : Int))
def Rt.fpEq : Option Int → Option Int → Bool | some a, some b => a = b | _, _ => false

mutual
def Val.keq : Val → Val → Bool
  | .arr a, .arr b => Val.keqList a b
  | .ctor t i a, .ctor u j b =>
    if t = "Double" then match a, b with
      | [.bits _ x], [.bits _ y] => u == t && Rt.fpEq (Rt.fpKey (2 ^ 63) 0x7FF0000000000000 x.toNat)
          (Rt.fpKey (2 ^ 63) 0x7FF0000000000000 y.toNat)
      | _, _ => false
    else if t = "Float" then match a, b with
      | [.bits _ x], [.bits _ y] => u == t && Rt.fpEq (Rt.fpKey (2 ^ 31) 0x7F800000 x.toNat)
          (Rt.fpKey (2 ^ 31) 0x7F800000 y.toNat)
      | _, _ => false
    else t == u && i == j && Val.keqList a b
  | .clos i a, .clos j b => i == j && Val.keqList a b
  | a, b => Val.beq a b
def Val.keqList : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => Val.keq x y && Val.keqList xs ys
  | _, _ => false
end

mutual
/-- There is no floating-point number in it. -/
def Val.noFp : Val → Bool
  | .arr a | .clos _ a => Val.noFpList a
  | .ctor t _ a => t != "Double" && t != "Float" && Val.noFpList a
  | _ => true
def Val.noFpList : List Val → Bool
  | [] => true
  | x :: xs => Val.noFp x && Val.noFpList xs
end

mutual
theorem Val.keq_iff : (a b : Val) → a.noFp = true → (Val.keq a b = true ↔ a = b)
  | .arr a, b, h => by
    cases b <;> simp [Val.keq, Val.beq]
    exact Val.keqList_iff a _ (by simpa [Val.noFp] using h)
  | .ctor t i a, b, h => by
    simp only [Val.noFp, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    cases b <;> simp [Val.keq, Val.beq, h.1.1, h.1.2, and_assoc]
    intro _ _; exact Val.keqList_iff a _ h.2
  | .clos i a, b, h => by
    cases b <;> simp [Val.keq, Val.beq]
    intro _; exact Val.keqList_iff a _ (by simpa [Val.noFp] using h)
  | .bits w a, b, _ => by rw [Val.keq, Val.beq_iff] <;> simp
  | .unit, b, _ | .bool _, b, _ | .str _, b, _ | .loc _, b, _ => by
    rw [Val.keq, Val.beq_iff] <;> simp
theorem Val.keqList_iff : (a b : List Val) → Val.noFpList a = true → (Val.keqList a b = true ↔ a = b)
  | [], b, _ => by cases b <;> simp [Val.keqList]
  | x :: xs, b, h => by
    simp only [Val.noFpList, Bool.and_eq_true] at h
    cases b <;> simp [Val.keqList, Val.keq_iff x _ h.1, Val.keqList_iff xs _ h.2]
end

namespace Rt

/-! ## Cells and numbers -/

def alloc (α : Type) [Codec α] (a : α) : PionM Addr := do
  let r ← allocM a
  pure ⟨r.loc⟩

def load (α : Type) [Codec α] (a : Addr) : PionM α := readM (a.ref α)

def store (α : Type) [Codec α] (a : Addr) (x : α) : PionM Unit := writeM (a.ref α) x

/-- `==` on a type whose equality is that of its values. -/
def eq {α : Type} [Codec α] (a b : α) : Bool := Val.beq (Codec.encode a) (Codec.encode b)

@[simp] theorem eq_iff {α : Type} [Codec α] (a b : α) : eq a b = true ↔ a = b := by
  unfold eq
  rw [Val.beq_iff]
  exact ⟨Codec.encode_inj, fun h => h ▸ rfl⟩

/-- The code of the `Eq` implementation `=`, for the types whose equality is that of their
values. -/
def eqCode : List Val → List Val → Expr
  | [], [a, b] => ITree.ret (Codec.encode (eq a b))
  | _, _ => ubE .typeError

/-! `==` on values with parts whose equality is a call of its own: `f` compares the parts, in
order and as far as the first difference. -/

def eqList {α : Type} (f : α → α → PionM Bool) (xs ys : List α) : PionM Bool :=
  if xs.length = ys.length then go xs ys else pure false
where go : List α → List α → PionM Bool
  | x :: xs, y :: ys => do if ← f x y then go xs ys else return false
  | _, _ => pure true
def eqOption {α : Type} (f : α → α → PionM Bool) : Option α → Option α → PionM Bool
  | none, none => pure true
  | some x, some y => f x y
  | _, _ => pure false
def eqSum {α β : Type} (f : α → α → PionM Bool) (g : β → β → PionM Bool) :
    α ⊕ β → α ⊕ β → PionM Bool
  | .inl x, .inl y => f x y
  | .inr x, .inr y => g x y
  | _, _ => pure false
def eqPair {α β : Type} (f : α → α → PionM Bool) (g : β → β → PionM Bool) (p q : α × β) :
    PionM Bool := do if ← f p.1 q.1 then g p.2 q.2 else return false

def len (n : Nat) : Aeneas.Std.I32 := ⟨BitVec.ofNat 32 n⟩

/-- The runtime's `PION_MAX_CONTAINER_LEN`. -/
def maxLen : Nat := 0x7FFFFFFF - 16

/-- `xs`, unless it is longer than a container can be. -/
def fits {α : Type} (xs : List α) : PionM (List α) :=
  if xs.length ≤ maxLen then pure xs else panicM "container too long"

/-- Room for `n` more, asked for ahead of time. Above the limit this panics. -/
def reserve (n : Int) : PionM Unit := if n ≤ maxLen then pure () else panicM "container too long"

def oob {α : Type} : PionM α := panicM "index out of bounds"

/-- `i` as an index below `n`. -/
def index (i : Aeneas.Std.I32) (n : Nat) : PionM Nat :=
  if 0 ≤ i.val ∧ i.val < n then pure i.val.toNat else oob

def nth {α : Type} (xs : List α) (i : Aeneas.Std.I32) : PionM α := do
  let k ← index i xs.length
  match xs[k]? with
  | some x => pure x
  | none => oob

/-- `lo..hi` of `xs`; out of range panics. -/
def slice {α : Type} (xs : List α) (lo hi : Aeneas.Std.I32) : PionM (List α) :=
  if 0 ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ xs.length then
    pure ((xs.drop lo.val.toNat).take (hi.val - lo.val).toNat)
  else panicM "slice out of bounds"

/-- `lo..hi` of `xs` with both ends moved into range. -/
def clampSlice {α : Type} (xs : List α) (lo hi : Aeneas.Std.I32) : List α :=
  let s := min lo.val.toNat xs.length
  let e := max s (min hi.val.toNat xs.length)
  (xs.drop s).take (e - s)

def indexOf {α : Type} [Codec α] (xs : List α) (x : α) : Option Aeneas.Std.I32 :=
  (xs.findIdx? (fun y => eq y x)).map len

/-! ## Array, FixedArray -/

namespace Array

def lit (α : Type) [Codec α] (xs : List α) : PionM Addr := alloc (List α) xs
def new (α : Type) [Codec α] : PionM Addr := lit α []
def with_capacity (α : Type) [Codec α] (n : Aeneas.Std.I32) : PionM Addr := do
  reserve n.val
  lit α []
def make (α : Type) [Codec α] (n : Aeneas.Std.I32) (x : α) : PionM Addr := do
  lit α (← fits (List.replicate n.val.toNat x))
def length (α : Type) [Codec α] (a : Addr) : PionM Aeneas.Std.I32 := do
  return len (← load (List α) a).length
def is_empty (α : Type) [Codec α] (a : Addr) : PionM Bool := do
  return (← load (List α) a).isEmpty
def get (α : Type) [Codec α] (a : Addr) (i : Aeneas.Std.I32) : PionM α := do
  nth (← load (List α) a) i
def set (α : Type) [Codec α] (a : Addr) (i : Aeneas.Std.I32) (x : α) : PionM Unit := do
  let xs ← load (List α) a
  let k ← index i xs.length
  store (List α) a (xs.set k x)
def push (α : Type) [Codec α] (a : Addr) (x : α) : PionM Unit := do
  let xs ← fits ((← load (List α) a) ++ [x])
  store (List α) a xs
def pop (α : Type) [Codec α] (a : Addr) : PionM (Option α) := do
  let xs ← load (List α) a
  match xs.getLast? with
  | none => pure none
  | some x => do
    store (List α) a xs.dropLast
    pure (some x)
def remove (α : Type) [Codec α] (a : Addr) (i : Aeneas.Std.I32) : PionM α := do
  let xs ← load (List α) a
  let x ← nth xs i
  store (List α) a (xs.eraseIdx i.val.toNat)
  pure x
def insert (α : Type) [Codec α] (a : Addr) (i : Aeneas.Std.I32) (x : α) : PionM Unit := do
  let xs ← load (List α) a
  let k ← index i (xs.length + 1)
  store (List α) a (← fits (xs.insertIdx k x))
def clear (α : Type) [Codec α] (a : Addr) : PionM Unit := store (List α) a []
def truncate (α : Type) [Codec α] (a : Addr) (n : Aeneas.Std.I32) : PionM Unit := do
  store (List α) a ((← load (List α) a).take n.val.toNat)
def reverse (α : Type) [Codec α] (a : Addr) : PionM Unit := do
  store (List α) a (← load (List α) a).reverse
def swap (α : Type) [Codec α] (a : Addr) (i j : Aeneas.Std.I32) : PionM Unit := do
  let xs ← load (List α) a
  let x ← nth xs i
  let y ← nth xs j
  store (List α) a ((xs.set i.val.toNat y).set j.val.toNat x)
def fill (α : Type) [Codec α] (a : Addr) (x : α) : PionM Unit := do
  store (List α) a ((← load (List α) a).map fun _ => x)
def extend (α : Type) [Codec α] (a b : Addr) : PionM Unit := do
  let ys ← load (List α) b
  store (List α) a (← fits ((← load (List α) a) ++ ys))
def copy (α : Type) [Codec α] (a : Addr) : PionM Addr := do lit α (← load (List α) a)
def contains (α : Type) [Codec α] (a : Addr) (x : α) : PionM Bool := do
  return (← load (List α) a).any fun y => eq y x
/-- `==`: the same elements. -/
def beq (α : Type) [Codec α] (a b : Addr) : PionM Bool := do
  return eq (← load (List α) a) (← load (List α) b)
/-- `==` where that of the elements is a call. Such a call may change the arrays, so each round
looks at them anew. -/
def beqBy (α : Type) [Codec α] (f : α → α → PionM Bool) (a b : Addr) : PionM Bool :=
  loopM (fun i : Nat => do
    let xs ← load (List α) a
    let ys ← load (List α) b
    if xs.length ≠ ys.length then return .inr false
    match xs[i]?, ys[i]? with
    | some x, some y => return if ← f x y then .inl (i + 1) else .inr false
    | _, _ => return .inr true) 0
def index_of (α : Type) [Codec α] (a : Addr) (x : α) : PionM (Option Aeneas.Std.I32) := do
  return indexOf (← load (List α) a) x
/-- Where `==` of the elements is a call: in order, up to the first that is equal to `x`. -/
def index_ofBy (α : Type) [Codec α] (f : α → α → PionM Bool) (a : Addr) (x : α) :
    PionM (Option Aeneas.Std.I32) :=
  loopM (fun i : Nat => do
    match (← load (List α) a)[i]? with
    | none => return .inr none
    | some y => return if ← f y x then .inr (some (len i)) else .inl (i + 1)) 0
def containsBy (α : Type) [Codec α] (f : α → α → PionM Bool) (a : Addr) (x : α) : PionM Bool := do
  return (← index_ofBy α f a x).isSome
/-- `xs` with `n` elements of `src` from `so` in it from `d`. -/
def splice {α : Type} (src xs : List α) (so d n : Aeneas.Std.I32) : PionM (List α) :=
  if 0 ≤ n.val ∧ 0 ≤ so.val ∧ so.val + n.val ≤ src.length ∧ 0 ≤ d.val ∧ d.val + n.val ≤ xs.length then
    pure (xs.take d.val.toNat ++ (src.drop so.val.toNat).take n.val.toNat ++
      xs.drop (d.val.toNat + n.val.toNat))
  else oob
def blit_to (α : Type) [Codec α] (a dst : Addr) (n so d : Aeneas.Std.I32) : PionM Unit := do
  let src ← load (List α) a
  store (List α) dst (← splice src (← load (List α) dst) so d n)
/-- `f 0`, `f 1`, .. in this order. -/
def makei (α : Type) [Codec α] (n : Aeneas.Std.I32) (f : ClosVal) : PionM Addr := do
  let ns ← fits (List.range n.val.toNat)
  lit α (← ns.mapM fun i => callClos α f [Codec.encode (len i)])
/-- `le` is the order of the element type, in which equal elements are the same. -/
def sort (α : Type) [Codec α] (le : α → α → Bool) (a : Addr) : PionM Unit := do
  store (List α) a ((← load (List α) a).mergeSort le)
def to_imm (α : Type) [Codec α] (a : Addr) : PionM (List α) := load (List α) a
def take_imm (α : Type) [Codec α] (a : Addr) : PionM (List α) := do
  let xs ← load (List α) a
  store (List α) a []
  pure xs

end Array

/-! ## ImmArray, ImmBytes -/

namespace ImmArray

def length {α : Type} (xs : List α) : Aeneas.Std.I32 := len xs.length
def is_empty {α : Type} (xs : List α) : Bool := xs.isEmpty
def get {α : Type} (xs : List α) (i : Aeneas.Std.I32) : PionM α := nth xs i
def contains {α : Type} [Codec α] (xs : List α) (x : α) : Bool := xs.any fun y => eq y x
def index_of {α : Type} [Codec α] (xs : List α) (x : α) : Option Aeneas.Std.I32 := indexOf xs x
def make {α : Type} (n : Aeneas.Std.I32) (x : α) : PionM (List α) :=
  fits (List.replicate n.val.toNat x)
/-- Where `==` of the elements is a call: in order, up to the first that is equal to `x`. -/
def findBy {α : Type} (f : α → α → PionM Bool) (x : α) : Nat → List α → PionM (Option Aeneas.Std.I32)
  | _, [] => pure none
  | n, y :: ys => do if ← f y x then return some (len n) else findBy f x (n + 1) ys
def index_ofBy {α : Type} (f : α → α → PionM Bool) (xs : List α) (x : α) :
    PionM (Option Aeneas.Std.I32) := findBy f x 0 xs
def containsBy {α : Type} (f : α → α → PionM Bool) (xs : List α) (x : α) : PionM Bool := do
  return (← index_ofBy f xs x).isSome

end ImmArray

/-! ## String -/

namespace String

def fitsStr (xs : List Byte) : PionM Str := do return ⟨← fits xs⟩

def key (s : Str) : List Nat := s.bytes.map (·.bv.toNat)
def lt (a b : Str) : Bool := decide (key a < key b)
def concat (a b : Str) : PionM Str := fitsStr (a.bytes ++ b.bytes)
def length (s : Str) : Aeneas.Std.I32 := len s.bytes.length
def is_empty (s : Str) : Bool := s.bytes.isEmpty
def code_unit_at (s : Str) (i : Aeneas.Std.I32) : PionM Aeneas.Std.I32 := do
  return Pion.U8.to_int (← nth s.bytes i)
def slice (s : Str) (lo hi : Aeneas.Std.I32) : PionM Str := do return ⟨← Rt.slice s.bytes lo hi⟩

/-- Where `p` first occurs in `s`. -/
def find (p : List Byte) : List Byte → Option Nat
  | [] => if p.isEmpty then some 0 else none
  | x :: xs => if p.isPrefixOf (x :: xs) then some 0 else (find p xs).map (· + 1)

/-- The pieces of a list between the occurrences of a nonempty `p`: `skip` elements of the
    current occurrence are left, `acc` is the current piece reversed. -/
def pieces (p : List Byte) : (skip : Nat) → (acc : List Byte) → List Byte → List (List Byte)
  | _, acc, [] => [acc.reverse]
  | skip + 1, acc, _ :: xs => pieces p skip acc xs
  | 0, acc, x :: xs =>
    if p.isPrefixOf (x :: xs) then acc.reverse :: pieces p (p.length - 1) [] xs
    else pieces p 0 (x :: acc) xs

def index_of (s p : Str) : Aeneas.Std.I32 :=
  match find p.bytes s.bytes with
  | some i => len i
  | none => (-1)#i32
def contains (s p : Str) : Bool := (find p.bytes s.bytes).isSome
def index_of_byte (s : Str) (b : Byte) : Aeneas.Std.I32 := index_of s ⟨[b]⟩
def starts_with (s p : Str) : Bool := p.bytes.isPrefixOf s.bytes
def ends_with (s p : Str) : Bool := p.bytes.isSuffixOf s.bytes
/-- How many bytes the character at the front has; a byte that starts none counts for one. -/
def charLen : List Byte → Nat
  | [] => 1
  | b :: bs =>
    let c := b.bv.toNat
    let n := if c < 0xC2 then 1 else if c < 0xE0 then 2 else if c < 0xF0 then 3
      else if c < 0xF5 then 4 else 1
    let t := (bs.take (n - 1)).map (·.bv.toNat)
    let cp := t.foldl (fun a x => a * 64 + x % 64) (c % 2 ^ (7 - n))
    if t.length = n - 1 ∧ (∀ x ∈ t, x / 64 = 2) ∧ (n = 3 → 0x800 ≤ cp) ∧ (n = 4 → 0x10000 ≤ cp) ∧
      ¬(0xD800 ≤ cp ∧ cp < 0xE000) ∧ cp ≤ 0x10FFFF then n else 1
/-- The characters of a list: `skip` bytes of the current one, `acc` reversed, are left. -/
def chars : (skip : Nat) → (acc : List Byte) → List Byte → List (List Byte)
  | _, acc, [] => if acc.isEmpty then [] else [acc.reverse]
  | skip + 1, acc, x :: xs => chars skip (x :: acc) xs
  | 0, acc, x :: xs =>
    let cs := chars (charLen (x :: xs) - 1) [x] xs
    if acc.isEmpty then cs else acc.reverse :: cs
/-- An empty separator splits into characters. -/
def split (s p : Str) : PionM Addr :=
  if p.bytes.isEmpty then Array.lit Str ((chars 0 [] s.bytes).map Str.mk)
  else Array.lit Str ((pieces p.bytes 0 [] s.bytes).map Str.mk)
def join (a : Addr) (sep : Str) : PionM Str := do
  fitsStr (List.intercalate sep.bytes ((← load (List Str) a).map Str.bytes))
def replace (s p t : Str) : PionM Str :=
  if p.bytes.isEmpty then pure s
  else fitsStr (List.intercalate t.bytes (pieces p.bytes 0 [] s.bytes))

def isSpace (b : Byte) : Bool :=
  b.bv == 32#8 || b.bv == 9#8 || b.bv == 10#8 || b.bv == 13#8
def trim (s : Str) : Str :=
  ⟨((s.bytes.dropWhile isSpace).reverse.dropWhile isSpace).reverse⟩

def digits (acc : Nat) : List Byte → Option Nat
  | [] => some acc
  | b :: bs =>
    let d := b.bv.toNat
    if 48 ≤ d ∧ d ≤ 57 then digits (acc * 10 + (d - 48)) bs else none
/-- An optional sign and at least one digit, nothing else. -/
def parse (s : Str) : Option Int :=
  match s.bytes with
  | [] => none
  | b :: bs =>
    if b.bv == 45#8 then
      if bs.isEmpty then none else (digits 0 bs).map fun n => -(n : Int)
    else if b.bv == 43#8 then
      if bs.isEmpty then none else (digits 0 bs).map fun n => (n : Int)
    else (digits 0 (b :: bs)).map fun n => (n : Int)
def to_int (s : Str) : Option Aeneas.Std.I32 :=
  (parse s).bind fun n =>
    if -2 ^ 31 ≤ n ∧ n < 2 ^ 31 then some ⟨BitVec.ofInt 32 n⟩ else none
def to_int64 (s : Str) : Option Aeneas.Std.I64 :=
  (parse s).bind fun n =>
    if -2 ^ 63 ≤ n ∧ n < 2 ^ 63 then some ⟨BitVec.ofInt 64 n⟩ else none

def ofInt (n : Int) : Str := Str.lit (toString n)
def ofBool (b : Bool) : Str := Str.lit (if b then "true" else "false")
def ofChar (c : Char) : Str := Str.lit (_root_.String.singleton c)

end String

/-- `Int::unsafe_to_char`, which checks. -/
def toChar (n : Aeneas.Std.I32) : PionM Char :=
  if 0 ≤ n.val ∧ n.val.toNat.isValidChar then pure (Char.ofNat n.val.toNat)
  else panicM "invalid char"

/-- `n as Char`: U+FFFD for a number that is none. -/
def castChar (n : Int) : Char :=
  if 0 ≤ n ∧ n.toNat.isValidChar then Char.ofNat n.toNat else Char.ofNat 0xFFFD

def boolToInt (b : Bool) : Aeneas.Std.I32 := if b then 1#i32 else 0#i32
def charToInt (c : Char) : Aeneas.Std.I32 := ⟨BitVec.ofNat 32 c.toNat⟩
def unwrapOr {α : Type} (o : Option α) (d : α) : α := o.getD d
def resUnwrapOr {α β : Type} (r : α ⊕ β) (d : α) : α :=
  match r with | .inl a => a | .inr _ => d

/-- Digits of `n` in base `b` up to 36, lowercase, in front of `ds` (`Nat.toDigits` stops at 16). -/
def radixDigits (b : Nat) (n : Nat) : List Char := go (n + 1) n [] where
  go : Nat → Nat → List Char → List Char
  | 0, _, ds => ds
  | fuel + 1, n, ds =>
    let d := n % b
    let ds := Char.ofNat (if d < 10 then 48 + d else 87 + d) :: ds
    if n / b = 0 then ds else go fuel (n / b) ds
def toRadix (n : Int) (b : Aeneas.Std.I32) : PionM Str :=
  if 2 ≤ b.val ∧ b.val ≤ 36 then
    pure (Str.lit ((if n < 0 then "-" else "") ++ _root_.String.ofList (radixDigits b.val.toNat n.natAbs)))
  else panicM "radix out of range"

/-! The bits of an integer. -/

def countOnes {w : Nat} (x : BitVec w) : Aeneas.Std.I32 :=
  len ((List.range w).countP fun i => x.getLsbD i)
def trailingZeros {w : Nat} (x : BitVec w) : Aeneas.Std.I32 :=
  len ((List.range w).takeWhile fun i => !x.getLsbD i).length
def leadingZeros {w : Nat} (x : BitVec w) : Aeneas.Std.I32 :=
  len ((List.range w).takeWhile fun i => !x.getMsbD i).length

def dNeg (d : Pion.Double) : Pion.Double := ⟨⟨d.bits.bv ^^^ 0x8000000000000000#64⟩⟩
def fNeg (x : Flt) : Flt := ⟨⟨x.bits.bv ^^^ 0x80000000#32⟩⟩
def dKey (d : Pion.Double) : Option Int := fpKey (2 ^ 63) 0x7FF0000000000000 d.bits.bv.toNat
def fKey (x : Flt) : Option Int := fpKey (2 ^ 31) 0x7F800000 x.bits.bv.toNat
def fpLt : Option Int → Option Int → Bool | some a, some b => a < b | _, _ => false
def fpLe : Option Int → Option Int → Bool | some a, some b => a ≤ b | _, _ => false
def fpInf (inf : Int) (k : Option Int) : Bool := k = some inf || k = some (-inf)
/-- `compare`: every NaN is the same and above all numbers. -/
def fpCmp : Option Int → Option Int → Aeneas.Std.I32
  | none, none => 0#i32
  | none, _ => 1#i32
  | _, none => (-1)#i32
  | some a, some b => if a < b then (-1)#i32 else if a = b then 0#i32 else 1#i32

/-! ## Map -/

namespace Map

variable (κ ν : Type) [Codec κ] [Codec ν]

/-- `==` on keys. -/
def keq {κ : Type} [Codec κ] (a b : κ) : Bool := Val.keq (Codec.encode a) (Codec.encode b)

theorem keq_iff {κ : Type} [Codec κ] (a b : κ) (h : (Codec.encode a).noFp = true) :
    keq a b = true ↔ a = b := by
  unfold keq
  rw [Val.keq_iff _ _ h]
  exact ⟨Codec.encode_inj, fun h => h ▸ rfl⟩

def find {κ ν : Type} [Codec κ] (m : List (κ × ν)) (k : κ) : Option ν :=
  (m.find? fun p => keq p.1 k).map (·.2)
/-- A key that is there stays the one it is: `-0.0` when `0.0` is set. -/
def put {κ ν : Type} [Codec κ] (m : List (κ × ν)) (k : κ) (v : ν) : List (κ × ν) :=
  if m.any (fun p => keq p.1 k) then m.map fun p => if keq p.1 k then (p.1, v) else p
  else m ++ [(k, v)]

def new : PionM Addr := alloc (List (κ × ν)) []
def with_capacity (_ : Aeneas.Std.I32) : PionM Addr := new κ ν
def length (m : Addr) : PionM Aeneas.Std.I32 := do return len (← load (List (κ × ν)) m).length
def is_empty (m : Addr) : PionM Bool := do return (← load (List (κ × ν)) m).isEmpty
def get (m : Addr) (k : κ) : PionM (Option ν) := do return find (← load (List (κ × ν)) m) k
def index_get (m : Addr) (k : κ) : PionM ν := do
  match find (← load (List (κ × ν)) m) k with
  | some v => pure v
  | none => panicM "key not found"
def contains (m : Addr) (k : κ) : PionM Bool := do
  return (find (← load (List (κ × ν)) m) k).isSome
def set (m : Addr) (k : κ) (v : ν) : PionM Unit := do
  store (List (κ × ν)) m (← fits (put (← load (List (κ × ν)) m) k v))
def remove (m : Addr) (k : κ) : PionM Unit := do
  store (List (κ × ν)) m ((← load (List (κ × ν)) m).filter fun p => !keq p.1 k)
/-- In any order: the runtime seeds its hash anew in every process. -/
def keys (m : Addr) : PionM Addr := do
  let ks := (← load (List (κ × ν)) m).map (·.1)
  Array.lit κ (← chooseM (List κ) fun xs => xs.Perm ks)
def clear (m : Addr) : PionM Unit := store (List (κ × ν)) m []
def copy (m : Addr) : PionM Addr := do alloc (List (κ × ν)) (← load (List (κ × ν)) m)

end Map

/-! ## Bytes -/

/-- What the cell of a `Bytes` holds. A view keeps the bytes that it was made of: `take_imm` leaves
them to the views, and from then on the `Bytes` itself is empty. -/
inductive Buf where
  | live (xs : List Byte)
  | taken (xs : List Byte)
  /-- A file mapped into memory, which cannot be written. It must not change while it is mapped. -/
  | mapped (xs : List Byte)

namespace Buf

def data : Buf → List Byte | live xs | taken xs | mapped xs => xs
/-- The bytes that the `Bytes` itself has. -/
def own : Buf → List Byte | live xs | mapped xs => xs | taken _ => []
def withData : Buf → List Byte → Buf
  | live _, xs => live xs
  | taken _, xs => taken xs
  | mapped _, xs => mapped xs

end Buf

instance : Codec Buf where
  encode
    | .live xs => Codec.encode xs
    | .taken xs => .ctor "taken" 0 [Codec.encode xs]
    | .mapped xs => .ctor "mapped" 0 [Codec.encode xs]
  decode
    | .ctor "taken" 0 [v] => (Codec.decode v).map .taken
    | .ctor "mapped" 0 [v] => (Codec.decode v).map .mapped
    | v => (Codec.decode v).map .live
  decode_encode b := by cases b <;> simp [Codec.decode_encode]

/-- C may change the bytes of a `Bytes` whose address it has, and not their number. -/
def bufShape : ShapeRel := fun v v' =>
  v = v' ∨ ∃ (c : Buf) (xs : List Byte), xs.length = c.data.length ∧ v = Codec.encode c ∧
    v' = Codec.encode (c.withData xs)

theorem bufShape_isPreorder : ShapeRel.IsPreorder bufShape := by
  refine ⟨fun _ => .inl rfl, ?_⟩
  rintro _ _ _ (rfl | ⟨c, xs, h1, rfl, rfl⟩) hbc
  · exact hbc
  rcases hbc with rfl | ⟨c', ys, h2, h3, rfl⟩
  · exact .inr ⟨c, xs, h1, rfl, rfl⟩
  obtain rfl := Codec.encode_inj h3
  refine .inr ⟨c, ys, ?_, rfl, ?_⟩
  · rw [h2, ← h1]; cases c <;> rfl
  · cases c <;> rfl

namespace Bytes

def lit (xs : List Byte) : PionM Addr := alloc Buf (.live xs)
/-- An empty file is not mapped: it gives an empty `Bytes` like any other. -/
def mapped (xs : List Byte) : PionM Addr := alloc Buf (if xs.isEmpty then .live [] else .mapped xs)
def to_imm (b : Addr) : PionM (List Byte) := do return (← load Buf b).own
/-- Changes the bytes to those that `f` gives, as many as there were. -/
def modify (b : Addr) (f : List Byte → PionM (List Byte)) : PionM Unit := do
  let c ← load Buf b
  let xs ← f c.own
  match c with
  | .live _ => store Buf b (.live xs)
  | .taken _ => pure ()
  | .mapped _ => panicM "cannot mutate read-only mmap Bytes"
def take_imm (b : Addr) : PionM (List Byte) := do
  match ← load Buf b with
  | .live xs => do
    store Buf b (.taken xs)
    pure xs
  | .taken _ => pure []
  | .mapped _ => panicM "cannot mutate read-only mmap Bytes"
def beq (a b : Addr) : PionM Bool := do return eq (← to_imm a) (← to_imm b)

end Bytes

def String.to_bytes (s : Str) : PionM Addr := Bytes.lit s.bytes

/-! ## StringBuilder -/

namespace StringBuilder

def new : PionM Addr := alloc Str ⟨[]⟩
def with_capacity (n : Aeneas.Std.I32) : PionM Addr := do
  reserve n.val
  new
def append (sb : Addr) (xs : List Byte) : PionM Unit := do
  store Str sb (← String.fitsStr ((← load Str sb).bytes ++ xs))
def write_string (sb : Addr) (s : Str) : PionM Unit := append sb s.bytes
/-- The runtime first makes room for the longest text a `Double` can have. -/
def write_double (sb : Addr) (d : Str) : PionM Unit := do
  reserve ((← load Str sb).bytes.length + 48)
  append sb d.bytes
def write_char (sb : Addr) (c : Char) : PionM Unit := append sb (String.ofChar c).bytes
def write_byte (sb : Addr) (b : Byte) : PionM Unit := append sb [b]
def write_substring (sb : Addr) (s : Str) (lo hi : Aeneas.Std.I32) : PionM Unit :=
  append sb (clampSlice s.bytes lo hi)
def write_bytes (sb b : Addr) : PionM Unit := do append sb (← Bytes.to_imm b)
/-- Stores what was written so far in new `Bytes` and starts again. -/
def take_bytes (sb : Addr) : PionM Addr := do
  let s ← load Str sb
  store Str sb ⟨[]⟩
  Bytes.lit s.bytes
def take_imm_bytes (sb : Addr) : PionM (List Byte) := do
  let s ← load Str sb
  store Str sb ⟨[]⟩
  pure s.bytes
def write_builder (sb other : Addr) : PionM Unit := do append sb (← load Str other).bytes
def length (sb : Addr) : PionM Aeneas.Std.I32 := do return String.length (← load Str sb)
def is_empty (sb : Addr) : PionM Bool := do return String.is_empty (← load Str sb)
def clear (sb : Addr) : PionM Unit := store Str sb ⟨[]⟩
def to_string (sb : Addr) : PionM Str := load Str sb

end StringBuilder

namespace Bytes

def new (n : Aeneas.Std.I32) : PionM Addr :=
  if n.val < 0 then panicM "negative length" else do
    lit (← fits (List.replicate n.val.toNat 0#u8))
def length (b : Addr) : PionM Aeneas.Std.I32 := do return len (← to_imm b).length
def is_empty (b : Addr) : PionM Bool := do return (← to_imm b).isEmpty
def get (b : Addr) (i : Aeneas.Std.I32) : PionM Byte := do nth (← to_imm b) i
def set (b : Addr) (i : Aeneas.Std.I32) (x : Byte) : PionM Unit :=
  modify b fun xs => do return xs.set (← index i xs.length) x
def copy (b : Addr) : PionM Addr := do lit (← to_imm b)
def to_string (b : Addr) : PionM Str := do return ⟨← to_imm b⟩
def slice (b : Addr) (lo hi : Aeneas.Std.I32) : PionM Addr := do
  lit (clampSlice (← to_imm b) lo hi)
def slice_to_string (b : Addr) (lo hi : Aeneas.Std.I32) : PionM Str := do
  return ⟨clampSlice (← to_imm b) lo hi⟩
def concat (a b : Addr) : PionM Addr := do lit (← fits ((← to_imm a) ++ (← to_imm b)))
/-- `n` bytes of `src` from `so` go to `dst` from `d`. -/
def blit (src : List Byte) (dst : Addr) (so d n : Aeneas.Std.I32) : PionM Unit :=
  modify dst fun xs => Array.splice src xs so d n
def blit_to (b dst : Addr) (so d n : Aeneas.Std.I32) : PionM Unit := do
  blit (← to_imm b) dst so d n
def copy_from_string (b : Addr) (d : Aeneas.Std.I32) (s : Str) (so n : Aeneas.Std.I32) : PionM Unit :=
  blit s.bytes b so d n
def copy_from_array (b : Addr) (d : Aeneas.Std.I32) (a : Addr) (so n : Aeneas.Std.I32) : PionM Unit := do
  blit (← load (List Byte) a) b so d n

/-- The number whose bytes, least significant first, are `xs`. -/
def leNat : List Byte → Nat
  | [] => 0
  | b :: bs => b.bv.toNat + 256 * leNat bs
def leBytes : Nat → Nat → List Byte
  | 0, _ => []
  | n + 1, x => ⟨BitVec.ofNat 8 x⟩ :: leBytes n (x / 256)

/-- The `n` bytes from `off` as a number; `be`: most significant first. -/
def rd (n : Nat) (be : Bool) (xs : List Byte) (off : Aeneas.Std.I32) : PionM (BitVec (8 * n)) :=
  if 0 ≤ off.val ∧ off.val + n ≤ xs.length then
    let w := (xs.drop off.val.toNat).take n
    pure (BitVec.ofNat _ (leNat (if be then w.reverse else w)))
  else oob
/-- Sign-extended, zero-extended to a signed type, and to an unsigned one. -/
def rdS (ty : Aeneas.Std.IScalarTy) (n : Nat) (be : Bool) (xs : List Byte) (off : Aeneas.Std.I32) :
    PionM (Aeneas.Std.IScalar ty) := do return ⟨(← rd n be xs off).signExtend _⟩
def rdZ (ty : Aeneas.Std.IScalarTy) (n : Nat) (be : Bool) (xs : List Byte) (off : Aeneas.Std.I32) :
    PionM (Aeneas.Std.IScalar ty) := do return ⟨(← rd n be xs off).zeroExtend _⟩
def rdU (ty : Aeneas.Std.UScalarTy) (n : Nat) (be : Bool) (xs : List Byte) (off : Aeneas.Std.I32) :
    PionM (Aeneas.Std.UScalar ty) := do return ⟨(← rd n be xs off).zeroExtend _⟩
/-- Writes the low `n` bytes of `x`. -/
def wr {w : Nat} (n : Nat) (be : Bool) (b : Addr) (off : Aeneas.Std.I32) (x : BitVec w) : PionM Unit :=
  modify b fun xs =>
    if 0 ≤ off.val ∧ off.val + n ≤ xs.length then
      let bs := leBytes n x.toNat
      pure (xs.take off.val.toNat ++ (if be then bs.reverse else bs) ++ xs.drop (off.val.toNat + n))
    else oob

end Bytes

/-- A view of `len` bytes from `start` of a `Bytes`. -/
abbrev BytesView : Type := Addr × Aeneas.Std.I32 × Aeneas.Std.I32

namespace BytesView

def bytes (v : BytesView) : PionM (List Byte) := do
  let xs := (← load Buf v.1).data
  if 0 ≤ v.2.1.val ∧ 0 ≤ v.2.2.val ∧ v.2.1.val + v.2.2.val ≤ xs.length then
    pure ((xs.drop v.2.1.val.toNat).take v.2.2.val.toNat)
  else ubM .typeError
def ofBytes (b : Addr) : PionM BytesView := do return (b, 0#i32, ← Bytes.length b)
def subview (v : BytesView) (lo hi : Aeneas.Std.I32) : PionM BytesView :=
  if 0 ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ v.2.2.val then
    pure (v.1, ⟨v.2.1.bv + lo.bv⟩, ⟨hi.bv - lo.bv⟩)
  else panicM "view out of bounds"
def length (v : BytesView) : Aeneas.Std.I32 := v.2.2
def is_empty (v : BytesView) : Bool := v.2.2.val = 0
def beq (v w : BytesView) : PionM Bool := do return eq (← bytes v) (← bytes w)

end BytesView

/-! ## Searches

`simd_find_*` and the like, on the bytes from `lo` to `hi`; `-1` says that there is none. -/

namespace Simd

abbrev I := Aeneas.Std.I32

def low (b : I) : Byte := ⟨b.bv.setWidth 8⟩
def pos (lo : I) : Option Nat → I
  | some i => ⟨lo.bv + BitVec.ofNat 32 i⟩
  | none => (-1)#i32
def findBy (p : Byte → Bool) (xs : List Byte) (lo hi : I) : PionM I := do
  return pos lo ((← slice xs lo hi).findIdx? p)
def find_byte (xs : List Byte) (lo hi a : I) : PionM I := findBy (· == low a) xs lo hi
def find_any2 (xs : List Byte) (lo hi a b : I) : PionM I :=
  findBy (fun x => x == low a || x == low b) xs lo hi
def find_any3 (xs : List Byte) (lo hi a b c : I) : PionM I :=
  findBy (fun x => x == low a || x == low b || x == low c) xs lo hi
def find_any4 (xs : List Byte) (lo hi a b c d : I) : PionM I :=
  findBy (fun x => x == low a || x == low b || x == low c || x == low d) xs lo hi
def find_ctrl_or2 (xs : List Byte) (lo hi a b : I) : PionM I :=
  findBy (fun x => x.bv.toNat < 0x20 || x == low a || x == low b) xs lo hi
def find_ascii_special2 (xs : List Byte) (lo hi a b : I) : PionM I :=
  findBy (fun x => x.bv.toNat < 0x20 || 0x80 ≤ x.bv.toNat || x == low a || x == low b) xs lo hi
def find (xs : List Byte) (lo hi : I) (p : List Byte) : PionM I := do
  return pos lo (String.find p (← slice xs lo hi))
def find_range (xs : List Byte) (lo hi : I) (p : List Byte) (plo phi : I) : PionM I := do
  let xs ← slice xs lo hi
  return pos lo (String.find (← slice p plo phi) xs)
def mismatch (a : List Byte) (alo ahi : I) (b : List Byte) (blo bhi : I) : PionM I := do
  let a ← slice a alo ahi
  let b ← slice b blo bhi
  return len ((a.zip b).takeWhile fun p => p.1 == p.2).length
def cmp (a : List Byte) (alo ahi : I) (b : List Byte) (blo bhi : I) : PionM I := do
  let a ← slice a alo ahi
  let b ← slice b blo bhi
  return if String.lt ⟨a⟩ ⟨b⟩ then (-1)#i32 else if String.lt ⟨b⟩ ⟨a⟩ then 1#i32 else 0#i32
/-- All bytes but those that go on with a UTF-8 character. -/
def count_chars (xs : List Byte) (lo hi : I) : PionM I := do
  return len ((← slice xs lo hi).countP fun x => x.bv.toNat / 64 ≠ 2)
def count_ones (xs : List Aeneas.Std.U64) (lo hi : I) : PionM Aeneas.Std.I64 := do
  return ⟨BitVec.ofNat 64 ((← slice xs lo hi).map fun x =>
    (List.range 64).countP fun i => x.bv.getLsbD i).sum⟩

end Simd

/-! ## Identity -/

/-- `physical_equal` on what is a value here: the same object holds the same value, and
    nothing else is said about which values share an object. -/
def sameObject {α : Type} (a b : α) : PionM Bool := chooseM Bool fun r => r = true → a = b

/-- An implementation of a trait as part of a function's value: the one that a type parameter of
the function stands for. The compiled program has a function for each choice instead, so this is
nothing that the function captured. -/
def dict (d : ClosVal) : Val := .ctor "dict" 0 [Codec.encode d]
def dictM : Val → PionM ClosVal
  | .ctor "dict" 0 [d] => decodeM ClosVal d
  | _ => ubM .typeError
def isDict : Val → Bool
  | .ctor "dict" _ _ => true
  | _ => false

mutual
/-- `v` without the names of the functions in it that captured nothing. -/
def noNames : Val → Val
  | .clos i vs => if vs.all isDict then .clos "" [] else .clos i (noNamesL vs)
  | .ctor t k vs => .ctor t k (noNamesL vs)
  | .arr vs => .arr (noNamesL vs)
  | v => v
def noNamesL : List Val → List Val
  | [] => []
  | v :: vs => noNames v :: noNamesL vs
end

/-- `physical_equal` on what may have functions in it. Of a function that captured nothing there is
one object for the whole program, and code generation may give that to several which do the same:
the default value of a parameter is written once and used by each call. -/
def sameObjectF {α : Type} [Codec α] (a b : α) : PionM Bool :=
  chooseM Bool fun r => r = true → noNames (Codec.encode a) = noNames (Codec.encode b)

/-- Two functions without captures may be one object .. -/
example (i j : ClosId) :
    noNames (Codec.encode (⟨i, []⟩ : ClosVal)) = noNames (Codec.encode (⟨j, []⟩ : ClosVal)) := by
  simp [Codec.encode, noNames]
/-- .. also when they come from a generic function .. -/
example (i j : ClosId) (d : ClosVal) :
    noNames (Codec.encode (⟨i, [dict d]⟩ : ClosVal)) = noNames (Codec.encode (⟨j, []⟩ : ClosVal)) := by
  simp [Codec.encode, noNames, dict, isDict]
/-- .. and with different captures they are not. -/
example : noNames (Codec.encode (⟨"f", [.bool true]⟩ : ClosVal)) ≠
    noNames (Codec.encode (⟨"f", [.bool false]⟩ : ClosVal)) := by
  simp [Codec.encode, noNames, noNamesL, isDict]

/-! ## Results that are not described

`prim β f args` is what the function `f` of the C runtime gives: some value that depends on
the arguments alone. -/

opaque prim (β : Type) [Inhabited β] (f : String) (args : List Val) : β

/-! ## Threads

What threads share changes in one atomic step each time, or waits while it cannot. -/

/-- One atomic step on the cell `a`: to `x'` with the result `r` where `f` gives `(x', r)`;
    waits where it gives nothing. -/
def atomicM {α β : Type} [Codec α] (a : Addr) (f : α → Option (α × β)) : PionM β :=
  (rmwE a.loc fun v =>
    match Codec.decode (α := α) v with
    | none => some (v, v)
    | some x => (f x).map fun p => (Codec.encode p.1, v)).bind fun v =>
  match (Codec.decode (α := α) v).bind f with
  | some (_, r) => ITree.ret r
  | none => ubM .typeError

namespace AtomicInt

abbrev I := Aeneas.Std.I32

def new (n : I) : PionM Addr := alloc I n
def load (a : Addr) : PionM I := (atomicReadE a.loc).bind (decodeM I)
def store (a : Addr) (n : I) : PionM Unit :=
  (atomicWriteE a.loc (Codec.encode n)).bind fun _ => pure ()
def fetch_add (a : Addr) (d : I) : PionM I := atomicM a fun n : I => some (⟨n.bv + d.bv⟩, n)

end AtomicInt

/-- Which thread runs this. -/
structure Tid where
  n : Nat

instance : Codec Tid where
  encode t := .ctor "tid" t.n []
  decode | .ctor "tid" n [] => some ⟨n⟩ | _ => none
  decode_encode _ := rfl

/-- The `#thread_local` values: by thread and name, `none` while the initializer runs. A cell with
`[]` in the initial heap. -/
opaque threadLocals : Addr

/-- The thread's own value of the `#thread_local` binding `key`, which `init` makes on the first
read. -/
def threadLocal (α : Type) [Codec α] (key : String) (init : PionM α) : PionM α := do
  let t ← tidM
  let mine := fun e : (Tid × String) × Option Val => e.1.1.n = t && e.1.2 = key
  let v ← atomicM threadLocals fun es : List ((Tid × String) × Option Val) =>
    match es.find? mine with
    | some e => some (es, some e.2)
    | none => some (((⟨t⟩, key), none) :: es, none)
  match v with
  | some (some v) => decodeM α v
  | some none => panicM "#thread_local reentry"
  | none => do
    let x ← init
    atomicM threadLocals fun es : List ((Tid × String) × Option Val) =>
      some (es.map fun e => if mine e then (e.1, some (Codec.encode x)) else e, ())
    pure x

/-! A mutex is the thread that holds it and the cell of its value. -/

namespace Mutex

/-- The thread `t` takes the mutex, or waits for it. -/
def hold (l : Addr) (t : Nat) : PionM Unit := do
  if !(← atomicM l fun o : Option Tid => match o with
    | none => some (some ⟨t⟩, true)
    | some u => if u.n = t then some (o, false) else none) then
    panicM "mutex locked again by the thread that holds it"
/-- Panics unless the thread holds the mutex. -/
def owned (l : Addr) (t : Nat) : PionM Bool :=
  atomicM l fun o : Option Tid => some (o, o.any fun u => u.n = t)

variable (α : Type) [Codec α]

def new (x : α) : PionM Addr := do
  let d ← alloc α x
  let l ← alloc (Option Tid) none
  alloc (Addr × Addr) (l, d)
/-- Waits for the mutex; gives the cell of its value. -/
def acquire (m : Addr) : PionM Addr := do
  let (l, d) ← load (Addr × Addr) m
  hold l (← tidM)
  pure d
/-- The cell of the value of a mutex that the thread holds. -/
def held (m : Addr) : PionM Addr := do
  let (l, d) ← load (Addr × Addr) m
  if !(← owned l (← tidM)) then panicM "unlock of a mutex that the thread does not hold"
  pure d
def release (m : Addr) : PionM Unit := do
  let _ ← held m
  let (l, _) ← load (Addr × Addr) m
  (atomicWriteE l.loc (Codec.encode (none : Option Tid))).bind fun _ => pure ()
def lock (m : Addr) : PionM α := do load α (← acquire m)
def unlock (m : Addr) : PionM Unit := release m
def unlock_with (m : Addr) (x : α) : PionM Unit := do
  store α (← held m) x
  release m
def with_lock (β : Type) [Codec β] (m : Addr) (f : ClosVal) : PionM β := do
  let d ← acquire m
  let r ← callClos β f [Codec.encode (← load α d)]
  release m
  pure r
/-- In place when the thread holds the mutex, and else under the mutex. -/
def set (m : Addr) (x : α) : PionM Unit := do
  let (l, d) ← load (Addr × Addr) m
  if ← owned l (← tidM) then store α d x
  else
    let d ← acquire m
    store α d x
    release m
def update (m : Addr) (f : ClosVal) : PionM Unit := do
  let d ← acquire m
  set α m (← callClos α f [Codec.encode (← load α d)])
  release m
def replace_with (β : Type) [Codec β] (m : Addr) (f : ClosVal) : PionM β := do
  let d ← acquire m
  let (x, r) ← callClos (α × β) f [Codec.encode (← load α d)]
  set α m x
  release m
  pure r
def replace (m : Addr) (x : α) : PionM α := do
  let d ← acquire m
  let old ← load α d
  store α d x
  release m
  pure old

end Mutex

/-- C did what it cannot do, such as making up an object: nothing follows. -/
def never {α : Type} : PionM α := loopM (fun _ : Unit => pure (.inl ())) ()

namespace Channel

/-- The buffered values, oldest first; whether it is closed; the capacity, none if `≤ 0`. -/
abbrev St (α : Type) : Type := List α × Bool × Aeneas.Std.I32

variable (α : Type) [Codec α]

def new (cap : Aeneas.Std.I32) : PionM Addr := alloc (St α) ([], false, cap)

def put (x : α) : St α → Option (St α × Bool)
  | (buf, closed, cap) =>
    if closed then some ((buf, closed, cap), false)
    else if cap.val ≤ 0 ∨ buf.length < cap.val then some ((buf ++ [x], closed, cap), true)
    else none
def take : St α → Option (St α × Option α)
  | (x :: buf, closed, cap) => some ((buf, closed, cap), some x)
  | ([], closed, cap) => if closed then some (([], closed, cap), none) else none

def send (c : Addr) (x : α) : PionM Bool := atomicM c (put α x)
def try_send (c : Addr) (x : α) : PionM (Bool ⊕ Unit) :=
  atomicM c fun s : St α => match put α x s with
    | some (s', r) => some (s', .inl r)
    | none => some (s, .inr ())
def recv (c : Addr) : PionM (Option α) := atomicM c (take α)
def try_recv (c : Addr) : PionM (Option α ⊕ Unit) :=
  atomicM c fun s : St α => match take α s with
    | some (s', r) => some (s', .inl r)
    | none => some (s, .inr ())
/-- Nothing is said about time, so this may give up at any point where the channel is empty. -/
def recv_timeout (c : Addr) (_ : Aeneas.Std.I64) : PionM (Option α ⊕ Unit) := try_recv α c
def close (c : Addr) : PionM Unit := atomicM c fun s : St α => some ((s.1, true, s.2.2), ())
def try_drain (c dst : Addr) (max : Aeneas.Std.I32) : PionM (Aeneas.Std.I32 ⊕ Unit) := do
  if max.val ≤ 0 then return .inl 0#i32
  let (xs, closed) ← atomicM c fun s : St α =>
    some ((s.1.drop max.val.toNat, s.2), (s.1.take max.val.toNat, s.2.1))
  if xs.isEmpty then return if closed then .inr () else .inl 0#i32
  store (List α) dst (← fits ((← load (List α) dst) ++ xs))
  return .inl (len xs.length)

end Channel

/-! A scope is the number of its threads that still run. -/

/-- The code of a spawned thread, which the linked code table has under `spawnId`. -/
def spawnId : ClosId := "Rt.spawn"
def spawnCode : List Val → List Val → Expr
  | [s, f], _ => do
    let s ← decodeM Addr s
    let f ← decodeM ClosVal f
    let _ ← callE f.id f.env []
    atomicM s fun n : Aeneas.Std.U64 => some (⟨n.bv - 1#64⟩, ())
    pure .unit
  | _, _ => ubE .typeError
def spawn (s : Addr) (f : ClosVal) : PionM Unit := do
  atomicM s fun n : Aeneas.Std.U64 => some (⟨n.bv + 1#64⟩, ())
  let _ ← spawnE spawnId [Codec.encode s, Codec.encode f]
/-- Runs `f` and waits for the threads it started. -/
def scope (f : ClosVal) : PionM Unit := do
  let s ← alloc Aeneas.Std.U64 0#u64
  let _ ← callE f.id f.env [Codec.encode s]
  atomicM s fun n : Aeneas.Std.U64 => if n.bv = 0#64 then some (n, ()) else none

/-! ## Strong, Weak

Both are the address of one cell. When the last `Strong` goes away is not described: a `Weak`
may be dead whenever it is asked. -/

namespace Strong

def new (α : Type) [Codec α] (x : α) : PionM Addr := alloc (Option α) (some x)
def get (α : Type) [Codec α] (s : Addr) : PionM α := do
  match ← load (Option α) s with
  | some x => pure x
  | none => ubM .typeError
def downgrade (s : Addr) : Addr := s

end Strong

namespace Weak

def empty (α : Type) [Codec α] : PionM Addr := alloc (Option α) none
def upgrade (α : Type) [Codec α] (w : Addr) : PionM (Option α) := do
  let x ← load (Option α) w
  return if ← chooseM Bool fun _ => True then x else none
def is_alive (α : Type) [Codec α] (w : Addr) : PionM Bool := do
  return (← upgrade α w).isSome

end Weak

/-! ## C

Memory reached through a raw pointer belongs to C: each access is a call of its own, whose
result may be anything. A container passed to a call is lent to it; one whose address was
taken (`array_data_ptr`) may change at any time from then on. -/

def lendStr (mode : LendMode) (a : Addr) : LendSpec :=
  ⟨a.loc, mode, fun v => ∃ s : Str, s.bytes.length ≤ maxLen ∧ v = Codec.encode s⟩
def lendBytes (mode : LendMode) (b : Addr) : PionM LendSpec := do
  let c ← load Buf b
  pure ⟨b.loc, mode, fun v => ∃ xs : List Byte, xs.length = c.data.length ∧ v = Codec.encode (c.withData xs)⟩
/-- An object that a call gets twice is lent once. -/
def lends : List LendSpec → List LendSpec
  | [] => []
  | s :: ss =>
    let ts := lends ss
    match ts.find? fun t => t.loc = s.loc with
    | none => s :: ts
    | some t =>
      ⟨s.loc, if s.mode = .readWrite then .readWrite else t.mode, fun v => s.shape v ∧ t.shape v⟩ ::
        ts.filter fun t => t.loc ≠ s.loc

/-- A function of the runtime that checks its arguments, in a way that is not described. -/
def mayPanic (f : String) : PionM Unit := do
  if ← chooseM Bool fun _ => True then panicM f

/-- What `bytes_copy_to_ptr` checks: `n` bytes from `off`, and somewhere to put them. -/
def checkCopy (xs : List Byte) (off : Aeneas.Std.I32) (dst : PionLean.Sem.Ptr) (n : Aeneas.Std.I32) :
    PionM Unit := do
  if off.val < 0 ∨ n.val < 0 ∨ xs.length < off.val + n.val then oob
  if 0 < n.val ∧ eq dst ⟨.ctor "null" 0 []⟩ then panicM "null destination"

/-- A call that does not return. -/
def extNoRet (α : Type) (f : String) (args : List Val) (lend : List LendSpec := []) : PionM α :=
  (extNoRetE f args lend).bind fun _ => unreachableM

/-! Containers of plain values in the result of a call are new: what C gives is their content. -/

def inArr {α : Type} (β : Type) [Codec β] (f : α → PionM β) (xs : List α) : PionM Addr := do
  Array.lit β (← xs.mapM f)
def inOption {α β : Type} (f : α → PionM β) : Option α → PionM (Option β)
  | none => pure none
  | some x => do return some (← f x)
def inSum {α β α' β' : Type} (f : α → PionM α') (g : β → PionM β') : α ⊕ β → PionM (α' ⊕ β')
  | .inl x => do return .inl (← f x)
  | .inr x => do return .inr (← g x)
def inPair {α β α' β' : Type} (f : α → PionM α') (g : β → PionM β') (p : α × β) :
    PionM (α' × β') := do
  let x ← f p.1
  let y ← g p.2
  pure (x, y)

namespace Ptr

def null : PionLean.Sem.Ptr := ⟨.ctor "null" 0 []⟩
def is_null (p : PionLean.Sem.Ptr) : Bool := eq p null
/-- The address of the buffer of the object at `a`, that has `n` elements. A buffer moves when it
grows, so two of these need not be the same; of nothing there may be none. -/
def buffer (a : Addr) (n : Nat) : PionM PionLean.Sem.Ptr := do
  let k ← chooseM (Option Aeneas.Std.U64) fun k => k = none → n = 0
  match k with
  | none => pure null
  | some k => pure ⟨.ctor "buffer" k.bv.toNat [.ctor "cell" a.loc []]⟩
/-- Of an array or a fixed array. -/
def array_data_ptr (α : Type) [Codec α] (a : Addr) : PionM PionLean.Sem.Ptr := do
  let n := (← load (List α) a).length
  (exposeE a.loc (sameArrLenShape α)).bind fun _ =>
    buffer a n
def bytes_data_ptr (b : Addr) : PionM PionLean.Sem.Ptr := do
  let c ← load Buf b
  (exposeE b.loc bufShape).bind fun _ =>
    buffer b c.own.length

/-- From here on C may call the function `c`: during any external call, or with `anyThread` at any
time from any thread, any number of times, with arguments and a result of its types. -/
def register (anyThread : Bool) (argOk : List (ExpRel → Val → Prop)) (retOk : ExpRel → Val → Prop)
    (c : ClosVal) : PionM Unit :=
  (registerCbE c.id c.env (fun e vs => List.Forall₂ (fun ok v => ok e v) argOk vs) retOk
    (anyThread := anyThread)).bind fun _ => pure ()
/-- `c_fn_ptr` of an `extern "C" fn` with a body, which `regs` registers. -/
def ofCFn (regs : List (PionM Unit)) : PionM PionLean.Sem.Ptr := do
  for r in regs do r
  extT PionLean.Sem.Ptr "c_fn_ptr" []

end Ptr

/-! ### Objects in the hands of C

Of the objects that Pion has, C itself makes strings, `Bytes` and arrays. Any other (a function, a
struct with an object in it, a `Map`, a `Mutex`, a value of a type parameter, ..) it has from Pion:
C keeps it, stores it or gives it back, and does not look into it or change it. An array, `Bytes`
or `StringBuilder` that C was given in this way it may change at any time from then on.

What C passes is a `View`: a plain value is itself, an object is its number in `objects`. For
each type there is a way to `give` a value to C and one to `take` it from C; for a type parameter
that is a dictionary with the methods `give`, `take` and `name`. -/

namespace C

abbrev View := PionLean.Sem.Ptr

/-- The objects given so far, each with the name of its type; the number is the index. A cell with
`[]` in the initial heap. -/
opaque objects : Addr

/-- Any value that C can have, for `Channel.useC`: of plain values, and of others. -/
def anyVal (α : Type) [Codec α] : PionM (Option α) := chooseM (Option α) fun _ => True
def anyObj {α : Type} (take : View → PionM α) : PionM (Option α) := do
  return some (← take (← chooseM View fun _ => True))
def drop {α : Type} (give : α → PionM View) (x : α) : PionM Unit := do let _ ← give x

def giveVal (α : Type) [Codec α] (x : α) : PionM View := pure ⟨Codec.encode x⟩
def takeVal (α : Type) [Codec α] (v : View) : PionM α :=
  match Codec.decode v.v with
  | some x => pure x
  | none => never

def nameVal (ty : PionM String) : PionM View := do return ⟨Codec.encode (← ty)⟩
def nameVia (d : ClosVal) : PionM String := callImpl String d "name" []
def giveVia (α : Type) [Codec α] (d : ClosVal) (x : α) : PionM View := callImpl View d "give" [Codec.encode x]
def takeVia (α : Type) [Codec α] (d : ClosVal) (v : View) : PionM α := callImpl α d "take" [v.v]

def giveObj (α : Type) [Codec α] (ty : PionM String) (x : α) : PionM View := do
  let n ← ty
  atomicM objects fun os : List (String × Val) =>
    some (os ++ [(n, Codec.encode x)], ⟨.ctor "object" os.length []⟩)
def takeObj (α : Type) [Codec α] (ty : PionM String) : View → PionM α
  | ⟨.ctor "object" i []⟩ => do
    let n ← ty
    match ← atomicM objects fun os : List (String × Val) => some (os, os[i]?) with
    | some (m, v) => if m = n then decodeM α v else never
    | none => never
  | _ => never
/-- `f` with a view of `x` that is C's only until `f` is done. -/
def lendObj (α : Type) [Codec α] (ty : PionM String) (x : α) {β : Type} (f : View → PionM β) : PionM β := do
  let v ← giveObj α ty x
  let y ← f v
  atomicM objects fun os : List (String × Val) => some (match v.v with
    | .ctor _ i _ => os.set i ("", .unit)
    | _ => os, ())
  pure y

def giveOption {α : Type} (f : α → PionM View) : Option α → PionM View
  | none => giveVal (Option View) none
  | some x => do giveVal (Option View) (some (← f x))
def takeOption {α : Type} (f : View → PionM α) (v : View) : PionM (Option α) := do
  match ← takeVal (Option View) v with
  | none => pure none
  | some x => do return some (← f x)
def giveSum {α β : Type} (f : α → PionM View) (g : β → PionM View) : α ⊕ β → PionM View
  | .inl x => do giveVal (View ⊕ View) (.inl (← f x))
  | .inr x => do giveVal (View ⊕ View) (.inr (← g x))
def takeSum {α β : Type} (f : View → PionM α) (g : View → PionM β) (v : View) : PionM (α ⊕ β) := do
  match ← takeVal (View ⊕ View) v with
  | .inl x => do return .inl (← f x)
  | .inr x => do return .inr (← g x)
def givePair {α β : Type} (f : α → PionM View) (g : β → PionM View) (p : α × β) : PionM View := do
  let x ← f p.1
  let y ← g p.2
  giveVal (View × View) (x, y)
def takePair {α β : Type} (f : View → PionM α) (g : View → PionM β) (v : View) : PionM (α × β) := do
  let (x, y) ← takeVal (View × View) v
  let x ← f x
  let y ← g y
  pure (x, y)
def giveList {α : Type} (f : α → PionM View) (xs : List α) : PionM View := do
  giveVal (List View) (← xs.mapM f)
def takeList {α : Type} (f : View → PionM α) (v : View) : PionM (List α) := do
  (← takeVal (List View) v).mapM f

/-- What C does to one element of an array that it shares with Pion, whose type has the dictionary
`d`: `(i, none)` reads it, `(i, some x)` puts `x` there. With `whole` C has the array itself and not
only the address of its buffer: past the end it adds an element, or takes the last one away. For an
array that it has only until a call returns, `whole` is a cell, which says whether that is so. -/
def slotId : ClosId := "Rt.C.slot"
def slotCode : List Val → List Val → Expr
  | [d, a, whole], [arg] => do
    let d ← dictM d
    let a ← decodeM Addr a
    let whole ← match ← decodeM (Bool ⊕ Addr) whole with
      | .inl b => pure b
      | .inr w => atomicM w fun b : Bool => some (b, b)
    let (i, v) ← takeVal (Aeneas.Std.U64 × Option View) ⟨arg⟩
    let i := i.bv.toNat
    match v with
    | none =>
      let x ← atomicM a fun xs : List Val =>
        some (if i < xs.length || !whole then xs else xs.dropLast, xs[i]?)
      match x with
      | some x => return (← giveVia Val d x).v
      | none => pure .unit
    | some v => do
      let x ← takeVia Val d v
      atomicM a fun xs : List Val =>
        some (if i < xs.length then xs.set i x
          else if whole && xs.length < maxLen then xs ++ [x] else xs, ())
      pure .unit
  | _, _ => ubE .typeError

/-- From here on C may do that at any time. -/
def share (d : ClosVal) (whole : Bool ⊕ Addr) (a : Addr) : PionM Unit := do
  for anyThread in [false, true] do
    (registerCbE slotId [dict d, Codec.encode a, Codec.encode whole] (fun _ vs => vs.length = 1)
      (fun _ _ => True) (anyThread := anyThread)).bind fun _ => pure ()

/-- C may put any value of the type into a cell: another number of elements, too. -/
def anyShape (α : Type) [Codec α] (len : α → Nat) : ShapeRel := fun v v' =>
  v = v' ∨ ∃ x : α, len x ≤ maxLen ∧ v' = Codec.encode x

theorem anyShape_isPreorder (α : Type) [Codec α] (len : α → Nat) :
    ShapeRel.IsPreorder (anyShape α len) := by
  refine ⟨fun _ => .inl rfl, ?_⟩
  rintro _ _ _ (rfl | h) h'
  · exact h'
  · rcases h' with rfl | h'
    · exact .inr h
    · exact .inr h'

/-! An array or `Bytes` that C made itself it still has when Pion gets it: the new cell is an object
of C's like any other, which it can pass again, also in the same call. -/

/-- An array of plain values, of which `d` is the dictionary. `share` is for a cell that is exposed
already, with a shape that keeps the length (`array_data_ptr`). -/
def giveFlat (α : Type) [Codec α] (d : ClosVal) (ty : PionM String) (a : Addr) : PionM View :=
  (exposeE a.loc (anyShape (List α) List.length)).bind fun _ => do
    share d (.inl true) a
    giveObj Addr ty a
def takeFlat (α : Type) [Codec α] (d : ClosVal) (ty : PionM String) (v : View) : PionM Addr :=
  match v with
  | ⟨.arr _⟩ => do
    let a ← Array.lit α (← takeVal (List α) v)
    let _ ← giveFlat α d ty a
    pure a
  | _ => takeObj Addr ty v
/-- An array for one call: what `extStart` says of it, and the cell of `share` if C has its buffer
for good (`array_data_ptr`). -/
structure Lent where
  spec : LendSpec
  whole : Option Addr
/-- C leaves whatever it likes in it. If it has the buffer for good, it does so at any time until
the call is `done`, as `share` says. -/
def lendArr (α : Type) [Codec α] (d : ClosVal) (mode : LendMode) (a : Addr) : PionM Lent := do
  let s : LendSpec := ⟨a.loc, mode, fun v => ∃ xs : List α, xs.length ≤ maxLen ∧ v = Codec.encode xs⟩
  if mode = .readWrite then
    if (← (isExposedE a.loc).bind (decodeM Bool)) then
      let w ← alloc Bool true
      share d (.inr w) a
      return ⟨s, some w⟩
  pure ⟨s, none⟩
/-- The call that `l` is of has returned. -/
def done (l : Lent) : PionM Unit :=
  match l.whole with
  | some w => atomicM w fun _ : Bool => some (false, ())
  | none => pure ()
/-- An array of others. -/
def giveArr (d : ClosVal) (ty : PionM String) (a : Addr) : PionM View := do
  share d (.inl true) a
  giveObj Addr ty a
def takeArr (d : ClosVal) (ty : PionM String) (v : View) : PionM Addr :=
  match v with
  | ⟨.arr _⟩ => do
    let a ← Array.lit Val (← takeList (takeVia Val d) v)
    let _ ← giveArr d ty a
    pure a
  | _ => takeObj Addr ty v
def giveBytes (ty : PionM String) (b : Addr) : PionM View :=
  (exposeE b.loc bufShape).bind fun _ => giveObj Addr ty b
def takeBytes (ty : PionM String) (v : View) : PionM Addr :=
  match v with
  | ⟨.arr _⟩ => do
    let b ← Bytes.lit (← takeVal (List Byte) v)
    let _ ← giveBytes ty b
    pure b
  | _ => takeObj Addr ty v
def giveBuilder (ty : PionM String) (b : Addr) : PionM View :=
  (exposeE b.loc (anyShape Str fun s => s.bytes.length)).bind fun _ => giveObj Addr ty b

/-- The code through which C enters a function that has objects as parameters or gives one. -/
def entryId : ClosId := "Rt.C.entry"
def entryCode : List Val → List Val → Expr
  | [c, ps, r], args => do
    let c ← decodeM ClosVal c
    let ps ← decodeM (List ClosVal) ps
    let r ← decodeM ClosVal r
    let args ← (ps.zip args).mapM fun (d, v) => takeVia Val d ⟨v⟩
    let y ← callE c.id c.env args
    return (← giveVia Val r y).v
  | _, _ => ubE .typeError

/-- `Ptr.register` for such a function; `ps` and `r` are the dictionaries of its parameters and
result. -/
def register (anyThread : Bool) (ps : List ClosVal) (r : ClosVal) (c : ClosVal) : PionM Unit :=
  (registerCbE entryId [Codec.encode c, Codec.encode ps, Codec.encode r]
    (fun _ vs => vs.length = ps.length) (fun _ _ => True) (anyThread := anyThread)).bind fun _ => pure ()
/-- A function in an array that C has: C may call it itself, and not only pass it on. -/
def giveFn (reg : Bool → ClosVal → PionM Unit) (ty : PionM String) (c : ClosVal) : PionM View := do
  reg false c
  reg true c
  giveObj ClosVal ty c

/-- `array_data_ptr` of an array of objects. -/
def array_data_ptr (d : ClosVal) (a : Addr) : PionM PionLean.Sem.Ptr := do
  share d (.inl false) a
  Ptr.buffer a (← load (List Val) a).length

end C

namespace Channel

/-! C can take values out of a channel, which `give` hands to it, and put any in that it can have:
`get` is one, if there is any. -/

variable (α : Type) [Codec α]

/-- What C does with a channel it was given: `n` times it takes the oldest value, puts one in,
closes it or calls back. -/
def useC (get : PionM (Option α)) (give : α → PionM Unit) (c : Addr) : Nat → PionM Unit
  | 0 => pure ()
  | n + 1 => do
    match ← chooseM (Bool × Bool) fun _ => True with
    | (false, false) => match ← atomicM c fun s : St α => some ((s.1.tail, s.2), s.1.head?) with
      | some x => give x
      | none => pure ()
    | (false, true) => match ← get with
      | some x => atomicM c fun s : St α => some (if s.2.1 then s else (s.1 ++ [x], s.2), ())
      | none => pure ()
    | (true, false) => close α c
    | (true, true) => do let _ ← extWaitE
    useC get give c n

/-- A call of the C function `f` that has the channel `c`, of the type that `ty` names, until it
returns: it may pass it to a function that it calls back. -/
def via (ty : PionM String) (get : PionM (Option α)) (give : α → PionM Unit) (fn : String) (c : Addr)
    (f : PionLean.Sem.Ptr) (ctx : Aeneas.Std.I64) : PionM Aeneas.Std.I64 :=
  C.lendObj Addr ty c fun v =>
    ITree.vis (.extStart fn [Codec.encode f, Codec.encode ctx, v.v] []) fun cid => do
      useC α get give c (← chooseM Aeneas.Std.U64 fun _ => True).bv.toNat
      let _ ← extWaitE
      ITree.vis (.extRet cid [] (Codec.retOk Aeneas.Std.I64)) (decodeM Aeneas.Std.I64)
def send_via (ty : PionM String) (get : PionM (Option α)) (give : α → PionM Unit) (c : Addr)
    (f : PionLean.Sem.Ptr) (ctx : Aeneas.Std.I64) (x : α) : PionM Aeneas.Std.I64 := do
  give x
  via α ty get give "send_via" c f ctx
/-- The value is there only if the result is `0`, and C had one to give. -/
def recv_via (ty : PionM String) (get : PionM (Option α)) (give : α → PionM Unit) (c : Addr)
    (f : PionLean.Sem.Ptr) (ctx : Aeneas.Std.I64) : PionM (α ⊕ Aeneas.Std.I64) := do
  let rc ← via α ty get give "recv_via" c f ctx
  if rc.bv = 0#64 then
    match ← get with
    | some x => pure (.inl x)
    | none => never
  else pure (.inr rc)

end Channel

/-! ## A whole program

`tableOf (Rt.codes ++ Px.a.codes ++ ..)` is its code table, and its start is `Rt.init`, then the
`init` of each package, then `main`. -/

def tableOf (cs : List (ClosId × (List Val → List Val → Expr))) : CodeTable := fun id =>
  (cs.find? fun c => c.1 = id).map Prod.snd

def codes : List (ClosId × (List Val → List Val → Expr)) :=
  [("implfn:=|equal", eqCode), (spawnId, spawnCode), (C.slotId, C.slotCode), (C.entryId, C.entryCode)]

/-- The constant at the address `x` is what `m` makes. Which address that is, is up to the
allocator: runs in which it is not the `x` that the program's text stands for do not go on. -/
def initCell (x : Addr) (m : PionM Addr) : PionM Unit := do
  let a ← m
  if a.loc = x.loc then pure () else never
/-- Likewise for a constant whose value, which `m` computes, is kept in a cell at `x`. -/
def initSlot {α : Type} [Codec α] (x : Addr) (m : PionM α) : PionM Unit :=
  initCell x do alloc α (← m)

def init : PionM Unit := do
  initSlot C.objects (pure ([] : List (String × Val)))
  initSlot threadLocals (pure ([] : List ((Tid × String) × Option Val)))

end Rt

end PionLean.Sem
