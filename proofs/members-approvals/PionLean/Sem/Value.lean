/-
Runtime values, exposure location traversal, type codecs, failure categories,
callback descriptors, one-shot buffer lend specs, and external call trace events
for Pion's operational semantics.
Scalar values use `Val.bits w b` to cover all Aeneas integer widths, `Char`,
and `Pion.Double` bit patterns alongside `Val.str` for strings, reusing
`Aeneas.Std` scalar types and `Pion.Double` directly without wrapper duplication.
Intentional panics (`FailKind.panic`) record `.abort msg` in the trace and
diverge cleanly (not UB), whereas undefined behavior (`FailKind.ub`) gets stuck.
-/

import PionLean.Basic

namespace PionLean.Sem

/-- Heap location identifier. -/
abbrev Loc := Nat

/-- Globally unique closure code identifier (module-qualified by the extractor). -/
abbrev ClosId := String

/-- Unique external-call identifier pairing `.call` and `.ret` trace events. -/
abbrev CallId := Nat

/-- First-order universal heap value in `Type 0`.
    Fixed-width integers, `Char`, and `Pion.Double` share the `bits` bit-pattern
    representation; strings use `str`. -/
inductive Val : Type 0 where
  | unit
  | bits (w : Nat) (b : BitVec w)
  | bool (b : Bool)
  | str (s : String)
  | loc (l : Loc)
  | arr (elems : List Val)
  | ctor (typeId : String) (tag : Nat) (fields : List Val)
  | clos (id : ClosId) (env : List Val)
  deriving Inhabited

/-- Relational shape on an exposed heap cell: `R v v'` means foreign C code
    may mutate the cell's value from `v` to `v'`. Exposed cells require `R` to
    be reflexive and transitive (`ShapeRel.IsPreorder R`). -/
abbrev ShapeRel : Type 0 := Val → Val → Prop

/-- Reflexivity and transitivity required of every exposed cell's shape relation. -/
def ShapeRel.IsPreorder (R : ShapeRel) : Prop :=
  (∀ v, R v v) ∧ (∀ a b c, R a b → R b c → R a c)

/-- Lift a unary shape predicate `P : Val → Prop` to a reflexive, transitive
    relation `ShapeRel`: C may change any value satisfying `P` to another value
    satisfying `P`, and otherwise can only leave it unchanged. -/
def predShape (P : Val → Prop) : ShapeRel :=
  fun v v' => v = v' ∨ (P v ∧ P v')

theorem predShape_isPreorder (P : Val → Prop) : ShapeRel.IsPreorder (predShape P) := by
  refine ⟨fun _ => Or.inl rfl, fun a b c hab hbc => ?_⟩
  rcases hab with rfl | ⟨ha, hb⟩
  · exact hbc
  · rcases hbc with rfl | ⟨_, hc⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hc⟩

theorem predShape_apply {P : Val → Prop} {v v' : Val} (hv : P v) (hr : predShape P v v') :
    P v' := by
  rcases hr with rfl | ⟨_, hv'⟩
  · exact hv
  · exact hv'

/-- Exposure-and-shape relation passed to `Codec.retOk`, `CallbackEntry`, and
    `checkRet`: `expRel l P` means location `l` is exposed and every value reachable
    from its current value via its shape relation satisfies `P` (or, at `extRet`,
    is an unexposed lent location whose returned value satisfies `P`). -/
abbrev ExpRel := Loc → (Val → Prop) → Prop

/- Collect all heap locations syntactically contained inside a value or list of values. -/
mutual
/-- Collect all heap locations syntactically contained inside a value. -/
def Val.locs : Val → List Loc
  | .unit => []
  | .bits _ _ => []
  | .bool _ => []
  | .str _ => []
  | .loc l => [l]
  | .arr elems => Val.locsList elems
  | .ctor _ _ fields => Val.locsList fields
  | .clos _ env => Val.locsList env

def Val.locsList : List Val → List Loc
  | [] => []
  | v :: vs => Val.locs v ++ Val.locsList vs
end

/-- Every heap location occurring inside `v` satisfies `P`. -/
def Val.allLocs (P : Loc → Prop) (v : Val) : Prop :=
  ∀ l ∈ v.locs, P l

/-- Every heap location occurring inside any value in `vs` satisfies `P`. -/
def Val.allLocsList (P : Loc → Prop) (vs : List Val) : Prop :=
  ∀ l ∈ Val.locsList vs, P l

theorem Val.allLocs_mono {P Q : Loc → Prop} (h : ∀ l, P l → Q l) {v : Val}
    (hv : v.allLocs P) : v.allLocs Q :=
  fun l hl => h l (hv l hl)

theorem Val.allLocsList_mono {P Q : Loc → Prop} (h : ∀ l, P l → Q l) {vs : List Val}
    (hvs : Val.allLocsList P vs) : Val.allLocsList Q vs :=
  fun l hl => h l (hvs l hl)

@[simp] theorem Val.locs_unit : Val.locs .unit = [] := rfl
@[simp] theorem Val.locs_bits (w : Nat) (b : BitVec w) : Val.locs (.bits w b) = [] := rfl
@[simp] theorem Val.locs_bool (b : Bool) : Val.locs (.bool b) = [] := rfl
@[simp] theorem Val.locs_str (s : String) : Val.locs (.str s) = [] := rfl
@[simp] theorem Val.locs_loc (l : Loc) : Val.locs (.loc l) = [l] := rfl
@[simp] theorem Val.locsList_nil : Val.locsList [] = [] := rfl
@[simp] theorem Val.locsList_cons (v : Val) (vs : List Val) :
    Val.locsList (v :: vs) = Val.locs v ++ Val.locsList vs := rfl

theorem Val.allLocs_of_locs_nil {P : Loc → Prop} {v : Val} (h : v.locs = []) : v.allLocs P := by
  intro l hl; rw [h] at hl; cases hl

theorem Val.allLocsList_nil (P : Loc → Prop) : Val.allLocsList P [] := by
  intro l hl; cases hl

/-- Phantom-typed reference to a heap location. -/
structure Ref (α : Type 0) : Type 0 where
  loc : Loc
  deriving DecidableEq, Repr

/-- First-order representation of a Pion closure: code table entry plus captured values. -/
structure ClosVal : Type 0 where
  id : ClosId
  env : List Val

/-- Type-directed encoding between Lean types and first-order `Val : Type 0`,
    together with an exposure-aware return shape `retOk` used by `extT`. -/
class Codec (α : Type 0) where
  encode : α → Val
  decode : Val → Option α
  decode_encode : ∀ x : α, decode (encode x) = some x
  /-- Post-call return predicate for `extT α`, parameterized by the heap's
      exposure-and-shape relation `expRel : ExpRel`. -/
  retOk : ExpRel → Val → Prop :=
    fun _ v => (decode v).isSome = true
  retOk_implies_matches : ∀ expRel v, retOk expRel v → (decode v).isSome = true := by
    intro _ _ h; exact h

/-- Predicate stating that a runtime `Val` can be decoded into Lean type `α`. -/
def Codec.Matches (α : Type 0) [Codec α] (v : Val) : Prop :=
  (Codec.decode (α := α) v).isSome = true

theorem Codec.matches_encode {α : Type 0} [Codec α] (x : α) :
    Codec.Matches α (Codec.encode x) := by
  simp [Codec.Matches, Codec.decode_encode]

theorem Codec.decode_of_matches {α : Type 0} [Codec α] {v : Val} (h : Codec.Matches α v) :
    ∃ x : α, Codec.decode v = some x :=
  Option.isSome_iff_exists.mp h

theorem Codec.decode_of_retOk {α : Type 0} [Codec α] {expRel : ExpRel}
    {v : Val} (h : Codec.retOk α expRel v) :
    ∃ x : α, Codec.decode v = some x :=
  Option.isSome_iff_exists.mp (Codec.retOk_implies_matches expRel v h)

instance : Codec Unit where
  encode _ := .unit
  decode | .unit => some () | _ => none
  decode_encode _ := rfl

instance : Codec Bool where
  encode b := .bool b
  decode | .bool b => some b | _ => none
  decode_encode _ := rfl

instance {ty : Aeneas.Std.UScalarTy} : Codec (Aeneas.Std.UScalar ty) where
  encode n := .bits ty.numBits n.bv
  decode
    | .bits w b => if h : w = ty.numBits then some ⟨h ▸ b⟩ else none
    | _ => none
  decode_encode _ := by simp

instance {ty : Aeneas.Std.IScalarTy} : Codec (Aeneas.Std.IScalar ty) where
  encode n := .bits ty.numBits n.bv
  decode
    | .bits w b => if h : w = ty.numBits then some ⟨h ▸ b⟩ else none
    | _ => none
  decode_encode _ := by simp

instance : Codec Char where
  encode c := .bits 32 c.val.toBitVec
  decode
    | .bits 32 b =>
      if h : UInt32.isValidChar ⟨b⟩ then some ⟨⟨b⟩, h⟩ else none
    | _ => none
  decode_encode c := by
    cases c with | mk v hv =>
    cases v with | ofBitVec bv =>
    change (if h : UInt32.isValidChar (UInt32.ofBitVec bv)
      then some (Char.mk (UInt32.ofBitVec bv) h) else none) =
      some (Char.mk (UInt32.ofBitVec bv) hv)
    simp [hv]

instance : Codec String where
  encode s := .str s
  decode | .str s => some s | _ => none
  decode_encode _ := rfl

instance : Codec Pion.Double where
  encode d := .ctor "Double" 0 [.bits 64 d.bits.bv]
  decode | .ctor "Double" 0 [.bits 64 b] => some ⟨⟨b⟩⟩ | _ => none
  decode_encode _ := rfl

instance {α : Type 0} [Codec α] : Codec (Ref α) where
  encode r := .loc r.loc
  decode | .loc l => some ⟨l⟩ | _ => none
  decode_encode _ := rfl
  retOk expRel v := ∃ l : Loc, v = .loc l ∧ expRel l (Codec.Matches α)
  retOk_implies_matches _ _ h := by
    obtain ⟨l, rfl, _⟩ := h
    rfl

instance : Codec ClosVal where
  encode c := .clos c.id c.env
  decode | .clos id env => some ⟨id, env⟩ | _ => none
  decode_encode _ := rfl

instance : Codec Val where
  encode v := v
  decode v := some v
  decode_encode _ := rfl

instance {α β : Type 0} [Codec α] [Codec β] : Codec (α × β) where
  encode p := .ctor "Pair" 0 [Codec.encode p.1, Codec.encode p.2]
  decode
    | .ctor "Pair" 0 [va, vb] =>
      match Codec.decode va, Codec.decode vb with
      | some a, some b => some (a, b)
      | _, _ => none
    | _ => none
  decode_encode p := by
    rcases p with ⟨a, b⟩
    simp [Codec.decode_encode]
  retOk expRel v :=
    ∃ va vb, v = .ctor "Pair" 0 [va, vb] ∧
      Codec.retOk α expRel va ∧ Codec.retOk β expRel vb
  retOk_implies_matches expRel _ h := by
    obtain ⟨va, vb, rfl, ha, hb⟩ := h
    obtain ⟨a, hda⟩ := Codec.decode_of_retOk ha
    obtain ⟨b, hdb⟩ := Codec.decode_of_retOk hb
    simp [hda, hdb]

instance {α β : Type 0} [Codec α] [Codec β] : Codec (α ⊕ β) where
  encode
    | .inl a => .ctor "Sum" 0 [Codec.encode a]
    | .inr b => .ctor "Sum" 1 [Codec.encode b]
  decode
    | .ctor "Sum" 0 [va] => Sum.inl <$> Codec.decode va
    | .ctor "Sum" 1 [vb] => Sum.inr <$> Codec.decode vb
    | _ => none
  decode_encode
    | .inl a => by simp [Codec.decode_encode]
    | .inr b => by simp [Codec.decode_encode]
  retOk expRel v :=
    (∃ va, v = .ctor "Sum" 0 [va] ∧ Codec.retOk α expRel va) ∨
    (∃ vb, v = .ctor "Sum" 1 [vb] ∧ Codec.retOk β expRel vb)
  retOk_implies_matches expRel _ h := by
    rcases h with ⟨va, rfl, ha⟩ | ⟨vb, rfl, hb⟩
    · obtain ⟨a, hda⟩ := Codec.decode_of_retOk ha
      simp [hda]
    · obtain ⟨b, hdb⟩ := Codec.decode_of_retOk hb
      simp [hdb]

instance {α : Type 0} [Codec α] : Codec (Option α) where
  encode
    | none => .ctor "Option" 0 []
    | some a => .ctor "Option" 1 [Codec.encode a]
  decode
    | .ctor "Option" 0 [] => some none
    | .ctor "Option" 1 [va] => some <$> Codec.decode va
    | _ => none
  decode_encode
    | none => rfl
    | some a => by simp [Codec.decode_encode]
  retOk expRel v :=
    v = .ctor "Option" 0 [] ∨
    (∃ va, v = .ctor "Option" 1 [va] ∧ Codec.retOk α expRel va)
  retOk_implies_matches expRel _ h := by
    rcases h with rfl | ⟨va, rfl, ha⟩
    · rfl
    · obtain ⟨a, hda⟩ := Codec.decode_of_retOk ha
      simp [hda]

/-- Decode each element of a `List Val` using `Codec α`. -/
def decodeValList {α : Type 0} [Codec α] : List Val → Option (List α)
  | [] => some []
  | v :: vs =>
    match Codec.decode (α := α) v, decodeValList vs with
    | some x, some xs => some (x :: xs)
    | _, _ => none

theorem decodeValList_map_encode {α : Type 0} [Codec α] (xs : List α) :
    decodeValList (xs.map Codec.encode) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [decodeValList, Codec.decode_encode, ih]

theorem decodeValList_isSome_of_all {α : Type 0} [Codec α] {vs : List Val}
    (hall : ∀ v ∈ vs, Codec.Matches α v) : (decodeValList (α := α) vs).isSome = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨x, hx⟩ := Codec.decode_of_matches (hall v (List.mem_cons_self ..))
    have htl := ih (fun u hu => hall u (List.mem_cons_of_mem v hu))
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp htl
    simp [decodeValList, hx, hxs]

instance {α : Type 0} [Codec α] : Codec (List α) where
  encode xs := .arr (xs.map Codec.encode)
  decode
    | .arr vs => decodeValList vs
    | _ => none
  decode_encode xs := decodeValList_map_encode xs
  retOk expRel v :=
    ∃ vs, v = .arr vs ∧ ∀ u ∈ vs, Codec.retOk α expRel u
  retOk_implies_matches expRel _ h := by
    obtain ⟨vs, rfl, hall⟩ := h
    exact decodeValList_isSome_of_all (fun u hu => Codec.retOk_implies_matches expRel u (hall u hu))

/-- Shape predicate for a fixed-length byte array (`List Aeneas.Std.U8` of length `n`). -/
def byteArrayShape (n : Nat) (v : Val) : Prop :=
  ∃ bs : List Aeneas.Std.U8, bs.length = n ∧ v = Codec.encode bs

/-- Relational shape for a Pion `Array[α]` / `Bytes` whose element count is
    preserved by C mutations: if the cell currently holds `xs : List α`, C may
    mutate it only to a `List α` of the SAME length; if Pion later pushes or pops
    (changing the length), C must preserve the NEW length. -/
def sameArrLenShape (α : Type 0) [Codec α] : ShapeRel :=
  fun v v' => v = v' ∨
    ∃ xs ys : List α, xs.length = ys.length ∧ v = Codec.encode xs ∧ v' = Codec.encode ys

theorem sameArrLenShape_isPreorder (α : Type 0) [Codec α] :
    ShapeRel.IsPreorder (sameArrLenShape α) := by
  refine ⟨fun _ => Or.inl rfl, fun a b c hab hbc => ?_⟩
  rcases hab with rfl | ⟨xs, ys, hlen1, rfl, rfl⟩
  · exact hbc
  · rcases hbc with rfl | ⟨ys', zs, hlen2, heq, rfl⟩
    · exact Or.inr ⟨xs, ys, hlen1, rfl, rfl⟩
    · have hy : ys = ys' := by
        have hd := congrArg (Codec.decode (α := List α)) heq
        simp only [Codec.decode_encode, Option.some.injEq] at hd
        exact hd
      subst hy
      exact Or.inr ⟨xs, zs, hlen1.trans hlen2, rfl, rfl⟩

theorem sameArrLenShape_apply {α : Type 0} [Codec α] {xs : List α} {v' : Val}
    (hr : sameArrLenShape α (Codec.encode xs) v') :
    ∃ ys : List α, ys.length = xs.length ∧ v' = Codec.encode ys := by
  rcases hr with rfl | ⟨xs', ys, hlen, heq, rfl⟩
  · exact ⟨xs, rfl, rfl⟩
  · have hx : xs = xs' := by
      have hd := congrArg (Codec.decode (α := List α)) heq
      simp only [Codec.decode_encode, Option.some.injEq] at hd
      exact hd
    subst hx
    exact ⟨ys, hlen.symm, rfl⟩

/-- Relational shape for a byte array (`List U8`) preserving current length. -/
abbrev sameByteArrayLenShape : ShapeRel := sameArrLenShape Aeneas.Std.U8

theorem byteArray_locs_nil (bs : List Aeneas.Std.U8) :
    (Codec.encode bs).locs = [] := by
  change Val.locsList (bs.map fun b : Aeneas.Std.U8 => Val.bits 8 b.bv) = []
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [ih]

/-- Undefined behavior categories distinct from intentional `FailKind.panic`. -/
inductive UBKind : Type 0 where
  | divByZero
  | divOverflow
  | oob
  | dataRace
  | typeError
  | badClosId
  | unexposedAccess
  deriving DecidableEq, Repr

/-- Failure category: intentional runtime `panic` (records `.abort msg` and
    diverges, not stuck) vs undefined behavior `ub` (stuck). -/
inductive FailKind : Type 0 where
  | panic (msg : String)
  | ub (kind : UBKind)
  deriving DecidableEq, Repr

/-- Single recorded trace event in `PionState.trace`: external call start
    (recording lent cell values in `lend` order), external call return
    (recording lent cell values after return in `lend` order), or intentional
    panic abort. Exposed cells are NOT snapshotted in the trace because foreign
    C threads may mutate them at any time. -/
inductive TraceEvent : Type 0 where
  | call (cid : CallId) (fnName : String) (args : List Val) (lent : List Val)
  | ret (cid : CallId) (val : Val) (lentOut : List Val)
  | abort (msg : String)
  deriving Inhabited

/-- Chronological log of external calls and panics executed so far. -/
abbrev Trace := List TraceEvent

/-- Extract the call identifier of a trace event, if any. -/
def TraceEvent.callId? : TraceEvent → Option CallId
  | .call cid _ _ _ => some cid
  | .ret cid _ _ => some cid
  | .abort _ => none

/-- Deterministic fresh `CallId` strictly larger than all call IDs in `t`. -/
def nextCallId (t : Trace) : CallId :=
  t.foldl (fun acc ev =>
    match ev.callId? with
    | some c => max acc (c + 1)
    | none => acc) 0

theorem callId_lt_nextCallId {t : Trace} {ev : TraceEvent} {c : CallId}
    (hmem : ev ∈ t) (hcid : ev.callId? = some c) : c < nextCallId t := by
  have hgen : ∀ (xs : Trace) (init : CallId),
      ∀ e ∈ xs, ∀ cid, e.callId? = some cid →
        cid < xs.foldl (fun acc ev => match ev.callId? with | some c => max acc (c + 1) | none => acc) init := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
      intro init e he cid hce
      simp only [List.foldl_cons]
      have hmono : ∀ (ys : Trace) (a : CallId),
          a ≤ ys.foldl (fun acc ev => match ev.callId? with | some c => max acc (c + 1) | none => acc) a := by
        intro ys
        induction ys with
        | nil => intro a; exact Nat.le_refl a
        | cons y ys' ihy =>
          intro a
          simp only [List.foldl_cons]
          cases y.callId? with
          | none => exact ihy a
          | some cy => exact Nat.le_trans (Nat.le_max_left a (cy + 1)) (ihy (max a (cy + 1)))
      rcases List.mem_cons.mp he with rfl | htl
      · rw [hce]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self cid)
          (Nat.le_trans (Nat.le_max_right init (cid + 1)) (hmono tl _))
      · exact ih _ e htl cid hce
  exact hgen t 0 ev hmem c hcid

/-- Access mode for a one-shot heap cell lent to an external C call for its
    duration (trust assumption: C does not retain pointers past return). -/
inductive LendMode : Type 0 where
  | readOnly
  | readWrite
  deriving DecidableEq, Repr

/-- Specification of one heap cell lent to an external C call. -/
structure LendSpec : Type 0 where
  loc : Loc
  mode : LendMode
  shape : Val → Prop

/-- Registered Pion callback callable by foreign C code.
    Both `argShape` and `retShape` receive the heap's `ExpRel` (same relation
    form as `Codec.retOk`), so callbacks receiving or returning exposed pointers
    (e.g. `Ref I32` userdata) carry their exposure-and-shape invariants.
    - `anyThread = false`: synchronous callback invoked only during `extWait`.
    - `anyThread = true`: `#any_thread` callback; registration spawns an external
      driver thread that may call it concurrently at any time. -/
structure CallbackEntry : Type 0 where
  id : ClosId
  env : List Val
  argShape : ExpRel → List Val → Prop
  retShape : ExpRel → Val → Prop
  anyThread : Bool := false

end PionLean.Sem
