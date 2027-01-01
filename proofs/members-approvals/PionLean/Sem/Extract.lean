/-
Definitions that `pionc extract-lean` output refers to: the loop notation, calls that go
through the code table, and the shifts of the native backend.
-/

import PionLean.Basic
import PionLean.Sem.Lang

noncomputable section

namespace PionLean.Sem

open Aeneas.Data.Coinductive

/-- `for _ in forever do ..` is Pion's `loop`: `loopM` left by `break` or `return`. -/
structure Forever where

def forever : Forever := {}

instance : ForIn PionM Forever Unit where
  forIn _ init f := loopM (fun s => (f () s).bind fun r => match r with
    | .yield s' => ITree.ret (.inl s')
    | .done s' => ITree.ret (.inr s')) init

/-- The value of type `α` that `v` encodes; stuck when there is none. -/
def decodeM (α : Type 0) [Codec α] (v : Val) : PionM α :=
  match Codec.decode (α := α) v with
  | some a => pure a
  | none => ubM .typeError

/-- A call through the code table. Calls between mutually recursive functions take this
    form, so their bodies are ordinary definitions. -/
def callT (β : Type 0) [Codec β] (id : ClosId) (env args : List Val) : PionM β :=
  (callE id env args).bind (decodeM β)

/-- A call of the closure `c`. -/
def callClos (β : Type 0) [Codec β] (c : ClosVal) (args : List Val) : PionM β :=
  (callE c.id c.env args).bind (decodeM β)

/-- A call of the method `m` of a trait implementation: its name (`package|trait|type`) and the
    implementations it takes itself, as `Eq` for `Box[T]` takes the one for `T`. -/
def callImpl (β : Type 0) [Codec β] (impl : ClosVal) (m : String) (args : List Val) : PionM β :=
  (callE ("implfn:" ++ impl.id ++ "|" ++ m) impl.env args).bind (decodeM β)

/-- A point that is never reached, such as the one after a loop without `break`. -/
def unreachableM {α : Type 0} : PionM α := ubM .typeError

/-- Decodes the first of `fs` and goes on with the others. -/
def dField {α β : Type 0} [Codec α] (fs : List Val) (k : α → List Val → Option β) : Option β :=
  match fs with
  | v :: vs => (Codec.decode v).bind fun a => k a vs
  | [] => none

theorem dField_cons {α β : Type 0} [Codec α] (a : α) (fs : List Val)
    (k : α → List Val → Option β) : dField (Codec.encode a :: fs) k = k a fs := by
  simp [dField, Codec.decode_encode]

/-! Shifts take the count modulo `m`, the width of the machine register that is shifted:
32 for `Int` and `UInt`, 64 for the other types. -/

def iShl {ty : Aeneas.Std.IScalarTy} {w : Nat} (m : Nat) (x : Aeneas.Std.IScalar ty)
    (n : BitVec w) : Aeneas.Std.IScalar ty := ⟨x.bv <<< (n.toNat % m)⟩

def iShr {ty : Aeneas.Std.IScalarTy} {w : Nat} (m : Nat) (x : Aeneas.Std.IScalar ty)
    (n : BitVec w) : Aeneas.Std.IScalar ty := ⟨x.bv.sshiftRight (n.toNat % m)⟩

def uShl {ty : Aeneas.Std.UScalarTy} {w : Nat} (m : Nat) (x : Aeneas.Std.UScalar ty)
    (n : BitVec w) : Aeneas.Std.UScalar ty := ⟨x.bv <<< (n.toNat % m)⟩

def uShr {ty : Aeneas.Std.UScalarTy} {w : Nat} (m : Nat) (x : Aeneas.Std.UScalar ty)
    (n : BitVec w) : Aeneas.Std.UScalar ty := ⟨x.bv >>> (n.toNat % m)⟩

end PionLean.Sem
