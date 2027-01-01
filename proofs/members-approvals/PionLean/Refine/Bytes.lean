import PionLean.Refine.Ops
/-!
`Bytes`, `FixedArray`, `ImmArray` and `ImmBytes` in a refinement proof.

The cell of a `Bytes` holds what the cell of an `Array[Byte]` does as long as nobody took the bytes, and a
`FixedArray` is an array to the program, so most rules here are those of `Array`.
-/
namespace PionLean.Sem
open Aeneas.Std (Result)
open Iris.Std (LawfulPartialMap)

/-- The array of the model with the elements of `x`. -/
abbrev _root_.Pion.FixedArray.arr {α : Type} (x : Pion.FixedArray α) : Pion.Array α := ⟨x.val⟩
abbrev _root_.Pion.Bytes.arr (x : Pion.Bytes) : Pion.Array Byte := ⟨x.val⟩

instance {α β : Type} [Codec β] [Rep α β] : Rep (Pion.FixedArray α) Addr where
  rel H F x a := Rep.rel H F x.arr a
  mono h := Rep.mono h
  frame h := Rep.frame h
instance : Rep Pion.Bytes Addr where
  rel H F x a := Rep.rel H F x.arr a
  mono h := Rep.mono h
  frame h := Rep.frame h
/-- An immutable array has no cell: the program has its elements. -/
instance {α : Type} [Plain α] : Rep (Pion.ImmArray α) (List α) where
  rel _ _ x y := x.val = y ∧ y.length ≤ Rt.maxLen
  mono _ h := h
  frame _ h := h
instance (priority := low) {α β : Type} [Rep α β] : Rep (Pion.ImmArray α) (List β) where
  rel H F x y := List.Forall₂ (Rep.rel H F) x.val y ∧ y.length ≤ Rt.maxLen
  mono h := fun ⟨a, b⟩ => ⟨a.imp fun _ _ => Rep.mono h, b⟩
  frame h := fun ⟨a, b⟩ => ⟨a.imp fun _ _ => Rep.frame h, b⟩
instance : Plain Pion.Double := {}
instance : Rep Pion.ImmBytes (List Byte) where
  rel _ _ x y := x.val = y ∧ y.length ≤ Rt.maxLen
  mono _ h := h
  frame _ h := h

/-- A string of the model is the bytes that the program has. -/
instance : Rep String Str where
  rel _ _ x y := y = Str.lit x ∧ x.utf8ByteSize ≤ Rt.maxLen
  mono _ h := h
  frame _ h := h
theorem rep_str {H : Heap} {x : String} {y : Str} (e : Str.lit x = y) (hl : x.utf8ByteSize ≤ Rt.maxLen) : H.rep .none x y :=
  ⟨⟨e.symm, hl⟩, fun _ h => h.elim⟩
theorem str_rep {H : Heap} {F : Locs} {x : String} {y : Str} (h : H.rep F x y) :
    y = Str.lit x ∧ x.utf8ByteSize ≤ Rt.maxLen := h.rel
theorem lit_len (x : String) : (Str.lit x).bytes.length = x.utf8ByteSize := by
  show (x.toUTF8.data.toList.map Pion.StringBuilder.u8OfByte).length = _
  rw [List.length_map]; rfl

theorem rep_fix {H : Heap} {F : Locs} {α β : Type} [Codec β] [Rep α β] {x : Pion.FixedArray α} {a : Addr} :
    H.rep F x a ↔ H.rep F x.arr a := ⟨fun h => ⟨h.rel, h.dom⟩, fun h => ⟨h.rel, h.dom⟩⟩
theorem rep_bytes {H : Heap} {F : Locs} {x : Pion.Bytes} {a : Addr} :
    H.rep F x a ↔ H.rep F x.arr a := ⟨fun h => ⟨h.rel, h.dom⟩, fun h => ⟨h.rel, h.dom⟩⟩
theorem rep_memF {H : Heap} {F : Locs} {α β : Type} [Codec β] [Rep α β] {x : Pion.FixedArray α} {a : Addr}
    (h : H.rep F x a) : F a.loc := h.rel.1
theorem rep_memB {H : Heap} {F : Locs} {x : Pion.Bytes} {a : Addr} (h : H.rep F x a) : F a.loc := h.rel.1
/-- What the `H.rep` of an immutable array says. -/
def ImmOf {α : Type} (x : Pion.ImmArray α) (y : List α) : Prop := y = x.val ∧ x.val.length ≤ Rt.maxLen
def ImmOfB (x : Pion.ImmBytes) (y : List Byte) : Prop := y = x.val ∧ x.val.length ≤ Rt.maxLen
theorem immOf {H : Heap} {F : Locs} {α : Type} [Plain α] {x : Pion.ImmArray α} {y : List α} (h : H.rep F x y) :
    ImmOf x y := by obtain ⟨rfl, hl⟩ := h.rel; exact ⟨rfl, hl⟩
theorem immOfB {H : Heap} {F : Locs} {x : Pion.ImmBytes} {y : List Byte} (h : H.rep F x y) :
    ImmOfB x y := by obtain ⟨rfl, hl⟩ := h.rel; exact ⟨rfl, hl⟩
theorem rep_imm {H : Heap} {α : Type} [Plain α] {x : Pion.ImmArray α} {y : List α} (e : x.val = y)
    (hl : y.length ≤ Rt.maxLen) : H.rep .none x y := ⟨⟨e, hl⟩, fun _ h => h.elim⟩
theorem rep_immB {H : Heap} {x : Pion.ImmBytes} {y : List Byte} (e : x.val = y)
    (hl : y.length ≤ Rt.maxLen) : H.rep .none x y := ⟨⟨e, hl⟩, fun _ h => h.elim⟩

private theorem nan_bits (b : BitVec 64) : (((b >>> 52) &&& 0x7ff#64) == 0x7ff#64 && (b &&& 0x000fffffffffffff#64) != 0#64)
    = decide (0x7FF0000000000000 < b.toNat % 2 ^ 63) := by
  have h1 : (((b >>> 52) &&& 0x7ff#64) = 0x7ff#64) = (b.toNat / 2 ^ 52 % 2 ^ 11 = 2047) := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact congrArg (· = 2047) (Nat.and_two_pow_sub_one_eq_mod _ 11)
  have h2 : ((b &&& 0x000fffffffffffff#64) = 0#64) = (b.toNat % 2 ^ 52 = 0) := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    exact congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod _ 52)
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, h1, h2]
  have := b.isLt; omega
/-- The two ways to ask whether a number is none. -/
theorem isNone_dKey (d : Pion.Double) : Option.isNone (Rt.dKey d) = Pion.Double.is_nan d := by
  refine Eq.trans ?_ (nan_bits d.bits.bv).symm
  unfold Rt.dKey Rt.fpKey; dsimp only
  by_cases h : 0x7FF0000000000000 < d.bits.bv.toNat % 2 ^ 63
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

/-- What the cell of a `Bytes` holds. -/
theorem bytes_at {H : Heap} {F : Locs} {x : Pion.Bytes} {a : Addr} (h : H.rep F x a) :
    H.at Rt.Buf a (.live x.val) ∧ x.val.length ≤ Rt.maxLen := by
  obtain ⟨_, ys, h1, h2, h3⟩ := h.rel
  obtain rfl : x.val = ys := List.forall₂_eq_eq_eq ▸ h2
  exact ⟨h1, h3⟩
theorem bytes_rep {H : Heap} {F : Locs} {x : Pion.Bytes} {a : Addr} (hF : F a.loc) (hd : H.Has F)
    (h : H.at Rt.Buf a (.live x.val)) (hl : x.val.length ≤ Rt.maxLen) : H.rep F x a :=
  ⟨⟨hF, x.val, h, List.forall₂_same.2 fun _ _ => rfl, hl⟩, hd⟩

/-! ### Map -/

/-- Types whose keys the program compares as the model does. -/
class PlainKey (κ : Type) [Codec κ] [BEq κ] : Prop where
  keq : ∀ a b : κ, Rt.Map.keq a b = (a == b)
instance {ty : Aeneas.Std.UScalarTy} [BEq (Aeneas.Std.UScalar ty)] [LawfulBEq (Aeneas.Std.UScalar ty)] : PlainKey (Aeneas.Std.UScalar ty) where
  keq a b := by rw [Bool.eq_iff_iff, Rt.Map.keq_iff _ _ rfl, beq_iff_eq]
instance {ty : Aeneas.Std.IScalarTy} [BEq (Aeneas.Std.IScalar ty)] [LawfulBEq (Aeneas.Std.IScalar ty)] : PlainKey (Aeneas.Std.IScalar ty) where
  keq a b := by rw [Bool.eq_iff_iff, Rt.Map.keq_iff _ _ rfl, beq_iff_eq]

section Map
variable {κ ν : Type} [Codec κ] [Codec ν]

theorem map_find [BEq κ] [PlainKey κ] (m : List (κ × ν)) (k : κ) : Rt.Map.find m k = Pion.Map.listGet m k := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨k', v'⟩ := p
    unfold Rt.Map.find Pion.Map.listGet
    rw [List.find?_cons, PlainKey.keq]
    cases h : (k' == k)
    · simpa [Rt.Map.find] using ih
    · simp
theorem map_put [BEq κ] [LawfulBEq κ] [PlainKey κ] {m : List (κ × ν)} (h : (m.map Prod.fst).Nodup) (k : κ) (v : ν) :
    Rt.Map.put m k v = Pion.Map.listSet m k v ∧ ((Pion.Map.listSet m k v).map Prod.fst).Nodup ∧
      ∀ x ∈ (Pion.Map.listSet m k v).map Prod.fst, x = k ∨ x ∈ m.map Prod.fst := by
  induction m with
  | nil => exact ⟨rfl, by simp [Pion.Map.listSet], by simp [Pion.Map.listSet]⟩
  | cons p m ih =>
    obtain ⟨k', v'⟩ := p
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨i1, i2, i3⟩ := ih h.2
    unfold Rt.Map.put Pion.Map.listSet
    by_cases e : k' = k
    · subst e
      have hm : ∀ p ∈ m, Rt.Map.keq p.1 k' = false := fun p hp => by
        rw [PlainKey.keq, beq_eq_false_iff_ne]; intro e; exact h.1 (List.mem_map.2 ⟨p, hp, e⟩)
      have e2 : (m.map fun p => if Rt.Map.keq p.1 k' = true then (p.1, v) else p) = m := by
        conv_rhs => rw [← List.map_id m]
        exact List.map_congr_left fun p hp => by rw [hm p hp]; rfl
      simp only [List.any_cons, PlainKey.keq k' k', beq_self_eq_true, Bool.true_or, if_true, List.map_cons, e2]
      exact ⟨trivial, List.nodup_cons.2 h, fun x hx => by simpa using hx⟩
    · have e1 : (k' == k) = false := beq_eq_false_iff_ne.2 e
      simp only [List.any_cons, PlainKey.keq k' k, e1, Bool.false_or, List.map_cons, Bool.false_eq_true, if_false]
      refine ⟨?_, List.nodup_cons.2 ⟨fun hx => (i3 _ hx).elim e h.1, i2⟩, fun x hx => ?_⟩
      · rw [← i1]; unfold Rt.Map.put; split <;> rfl
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr (List.mem_cons_self ..)
        · exact (i3 x hx).imp id fun h => List.mem_cons_of_mem _ h

/-- The cell of a map holds its entries. -/
instance [Plain κ] [Plain ν] : Rep (Pion.Map κ ν) Addr where
  rel H F x a := F a.loc ∧ H.at (List (κ × ν)) a x.entries ∧ (x.entries.map Prod.fst).Nodup
  mono h := fun ⟨a, b, c⟩ => ⟨h _ a, b, c⟩
  frame h := fun ⟨a, b, c⟩ => ⟨a, (h _ a).trans b, c⟩
theorem rep_memM [Plain κ] [Plain ν] {H : Heap} {F : Locs} {x : Pion.Map κ ν} {a : Addr} (h : H.rep F x a) : F a.loc := h.rel.1
end Map

namespace Refines
variable {Γ : Ctx} {α α' β' : Type} [Codec β'] {H : Heap} {F : Locs} {a : Addr}

/-- An element of a list, by an index that is checked. -/
theorem nth {β : Type} {xs : List β} {i : Aeneas.Std.I32} {f : β → Result α'} {g : β → PionM β'}
    {Q : α' → β' → Heap → Prop} (h : ∀ x, Pion.listGet xs i = .ok x → Refines Γ H (f x) (g x) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.listGet xs i) f) (Rt.nth xs i >>= g) Q := by
  unfold Rt.nth Rt.index
  by_cases hi : 0 ≤ i.val ∧ i.val < xs.length
  · have hk : i.val.toNat < xs.length := by omega
    have he : Pion.listGet xs i = .ok xs[i.val.toNat] := by
      unfold Pion.listGet
      rw [dif_pos (by simpa only [Pion.inBounds] using hi)]; rfl
    rw [he]
    simp only [if_pos hi, pionM_pure_bind, List.getElem?_eq_getElem hk, rbind_ok]
    exact h _ he
  · simp only [if_neg hi, Rt.oob, panic_bind]
    exact panic

section Array
variable {β : Type} [Codec β] [Plain β] {xs : Pion.Array β} {r : Result α'} {Q : α' → β' → Heap → Prop}
/-- The elements of the array become `zs`. -/
theorem storeP {zs : List β} {g : Unit → PionM β'} (hx : H.rep F xs a) (hl : zs.length ≤ Rt.maxLen)
    (h : ∀ H', Heap.To (.one a) H H' → H'.rep F (⟨zs⟩ : Pion.Array β) a → Refines Γ H' r (g ()) Q) :
    Refines Γ H r (Rt.store (List β) a zs >>= g) Q := by
  obtain ⟨h0, ys, h1, h2, h3⟩ := hx.rel
  exact storeT h1 fun H' t1 t2 => h H' t1 ⟨⟨h0, _, t2, List.forall₂_same.2 fun _ _ => rfl, hl⟩, fun l hl => t1.dom l (hx.dom l hl)⟩
theorem loadP {g : List β → PionM β'} (hx : H.rep F xs a)
    (h : xs.val.length ≤ Rt.maxLen → Refines Γ H r (g xs.val) Q) : Refines Γ H r (Rt.load (List β) a >>= g) Q := by
  obtain ⟨_, ys, h1, h2, h3⟩ := hx.rel
  obtain rfl : xs.val = ys := List.forall₂_eq_eq_eq ▸ h2
  exact load h1 (h h3)
theorem to_immP {g : List β → PionM β'} (hx : H.rep F xs a)
    (h : xs.val.length ≤ Rt.maxLen → Refines Γ H r (g xs.val) Q) : Refines Γ H r (Rt.Array.to_imm β a >>= g) Q := loadP hx h
theorem clearP {g : Unit → PionM β'} (hx : H.rep F xs a)
    (h : ∀ H', Heap.To (.one a) H H' → H'.rep F (Pion.Array.clear xs) a → Refines Γ H' r (g ()) Q) :
    Refines Γ H r (Rt.Array.clear β a >>= g) Q := storeP hx (Nat.zero_le _) h
theorem truncateP {n : Aeneas.Std.I32} {g : Unit → PionM β'} (hx : H.rep F xs a)
    (h : ∀ H', Heap.To (.one a) H H' → H'.rep F (Pion.Array.truncate xs n) a → Refines Γ H' r (g ()) Q) :
    Refines Γ H r (Rt.Array.truncate β a n >>= g) Q := by
  unfold Rt.Array.truncate
  rw [pionM_bind_assoc]
  exact loadP hx fun hl => storeP hx (Nat.le_trans (List.length_take_le' _ _) hl) h
theorem extendP {F' : Locs} {ys : Pion.Array β} {b : Addr} {g : Unit → PionM β'} (hx : H.rep F xs a) (hy : H.rep F' ys b)
    (h : ∀ H', Heap.To (.one a) H H' → H'.rep F (Pion.Array.extend xs ys) a → Refines Γ H' r (g ()) Q) :
    Refines Γ H r (Rt.Array.extend β a b >>= g) Q := by
  unfold Rt.Array.extend
  rw [pionM_bind_assoc]
  refine loadP hy fun _ => ?_
  rw [pionM_bind_assoc]
  refine loadP hx fun _ => ?_
  unfold Rt.fits
  rw [pionM_bind_assoc]
  split
  · rw [pionM_pure_bind]; exact storeP hx (by assumption) h
  · rw [panic_bind]; exact panic
end Array

section Bytes
variable {x : Pion.Bytes}

theorem to_immB {r : Result α'} {g : List Byte → PionM β'} {Q : α' → β' → Heap → Prop} (hx : H.rep F x a)
    (h : Refines Γ H r (g x.val) Q) : Refines Γ H r (Rt.Bytes.to_imm a >>= g) Q := by
  unfold Rt.Bytes.to_imm
  rw [pionM_bind_assoc]
  refine load (bytes_at hx).1 ?_
  rw [pionM_pure_bind]; exact h

theorem to_immBP {r : Result α'} {g : List Byte → PionM β'} {Q : α' → β' → Heap → Prop} (hx : H.rep F x a)
    (h : x.val.length ≤ Rt.maxLen → Refines Γ H r (g x.val) Q) : Refines Γ H r (Rt.Bytes.to_imm a >>= g) Q :=
  to_immB hx (h (bytes_at hx).2)

theorem lenB {f : Aeneas.Std.I32 → Result α'} {g : Aeneas.Std.I32 → PionM β'} {Q : α' → β' → Heap → Prop}
    (hx : H.rep F x a) (h : ∀ n, Pion.Bytes.length x = .ok n → Refines Γ H (f n) (g n) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Bytes.length x) f) (Rt.Bytes.length a >>= g) Q := by
  have he : Pion.Bytes.length x = .ok (Rt.len x.val.length) := len_eq (bytes_at hx).2
  have h := h _ he
  rw [he, rbind_ok]
  unfold Rt.Bytes.length
  rw [pionM_bind_assoc]
  refine to_immB hx ?_
  rw [pionM_pure_bind]; exact h

theorem getB {i : Aeneas.Std.I32} {f : Aeneas.Std.U8 → Result α'} {g : Byte → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F x a)
    (h : ∀ v, Pion.Bytes.get x i = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Bytes.get x i) f) (Rt.Bytes.get a i >>= g) Q := by
  unfold Rt.Bytes.get
  rw [pionM_bind_assoc]
  exact to_immB hx (nth h)
theorem getBe {i j : Aeneas.Std.I32} {f : Aeneas.Std.U8 → Result α'} {g : Byte → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F x a) (hi : i = j)
    (h : ∀ v, Pion.Bytes.get x i = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Bytes.get x i) f) (Rt.Bytes.get a j >>= g) Q := hi ▸ getB hx h

theorem setB {i : Aeneas.Std.I32} {v : Aeneas.Std.U8} {f : Pion.Bytes → Result α'} {g : Unit → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F x a)
    (h : ∀ x' H', Pion.Bytes.set x i v = .ok x' → Heap.To (.one a) H H' → H'.rep F x' a →
      Refines Γ H' (f x') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Bytes.set x i v) f) (Rt.Bytes.set a i v >>= g) Q := by
  obtain ⟨h1, h2⟩ := bytes_at hx
  unfold Rt.Bytes.set Rt.Bytes.modify
  simp only [pionM_bind_assoc]
  refine load h1 ?_
  simp only [Rt.Buf.own]
  unfold Rt.index
  by_cases hi : 0 ≤ i.val ∧ i.val < x.val.length
  · have he : Pion.Bytes.set x i v = .ok ⟨x.val.set i.val.toNat v⟩ := by
      unfold Pion.Bytes.set Pion.listSet
      rw [if_pos (by simpa only [Pion.inBounds] using hi)]; simp only [rbind_ok]
    rw [he]
    rw [if_pos hi]
    simp only [pionM_pure_bind, rbind_ok]
    refine storeT h1 fun H' t1 t2 => h _ _ he t1 ?_
    exact bytes_rep hx.rel.1 (t1.has hx.dom) t2 (by simpa using h2)
  · rw [if_neg hi]
    simp only [Rt.oob, panic_bind]
    exact panic

/-- New bytes. -/
theorem litB {xs : List Byte} {r : Result α'} {g : Addr → PionM β'} {Q : α' → β' → Heap → Prop}
    (hl : xs.length ≤ Rt.maxLen)
    (h : ∀ a H', H.From .none (.one a) → Heap.To .none H H' → H'.rep (.one a) (⟨xs⟩ : Pion.Bytes) a →
      Refines Γ H' r (g a) Q) :
    Refines Γ H r (Rt.Bytes.lit xs >>= g) Q := by
  refine allocT fun a H' h1 h2 h3 => h a H' h1 h2 (bytes_rep rfl ?_ h3 hl)
  rintro l rfl
  unfold Heap.at at h3; rw [h3]; exact Option.some_ne_none _
theorem newB {n : Aeneas.Std.I32} {f : Pion.Bytes → Result α'} {g : Addr → PionM β'} {Q : α' → β' → Heap → Prop}
    (h : ∀ x a H', Pion.Bytes.newChecked n = .ok x → H.From .none (.one a) → Heap.To .none H H' →
      H'.rep (.one a) x a → Refines Γ H' (f x) (g a) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Bytes.newChecked n) f) (Rt.Bytes.new n >>= g) Q := by
  unfold Rt.Bytes.new
  by_cases hn : n.val < 0
  · rw [if_pos hn, panic_bind]; exact panic
  · have he : Pion.Bytes.newChecked n = .ok ⟨List.replicate n.val.toNat 0#u8⟩ := by
      unfold Pion.Bytes.newChecked Pion.listMake; rw [if_neg hn]
    rw [he, if_neg hn, rbind_ok]
    unfold Rt.fits
    simp only [pionM_bind_assoc]
    split
    next hf => rw [pionM_pure_bind]; exact litB hf fun a H' h1 h2 h3 => h _ a H' he h1 h2 h3
    · rw [panic_bind]; exact panic

/-- The same with the function of the model that cannot fail: the program stops where they differ. -/
theorem newBP {n : Aeneas.Std.I32} {r : Result α'} {g : Addr → PionM β'} {Q : α' → β' → Heap → Prop}
    (h : ∀ a H', H.From .none (.one a) → Heap.To .none H H' → H'.rep (.one a) (Pion.Bytes.new n) a →
      Refines Γ H' r (g a) Q) :
    Refines Γ H r (Rt.Bytes.new n >>= g) Q := by
  unfold Rt.Bytes.new
  split
  · rw [panic_bind]; exact panic
  · unfold Rt.fits
    simp only [pionM_bind_assoc]
    split
    next hf => rw [pionM_pure_bind]; exact litB hf h
    · rw [panic_bind]; exact panic

theorem beqB {y : Pion.Bytes} {b : Addr} {G : Locs} {r : Result α'} {g : Bool → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F x a) (hy : H.rep G y b) (h : Refines Γ H r (g (x == y)) Q) :
    Refines Γ H r (Rt.Bytes.beq a b >>= g) Q := by
  have e : Rt.eq x.val y.val = (x == y) := by
    rw [Rt.eq_beq]; cases x; cases y; rfl
  unfold Rt.Bytes.beq
  rw [pionM_bind_assoc]
  refine to_immB hx ?_
  rw [pionM_bind_assoc]
  refine to_immB hy ?_
  rw [pionM_pure_bind, e]; exact h
end Bytes

section FixedArray
variable {β : Type} [Codec β]

theorem lenF [Rep α β] {x : Pion.FixedArray α} {f : Aeneas.Std.I32 → Result α'} {g : Aeneas.Std.I32 → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F x a)
    (h : ∀ n, Pion.FixedArray.length x = .ok n → Refines Γ H (f n) (g n) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.FixedArray.length x) f) (Rt.Array.length β a >>= g) Q :=
  len (rep_fix.1 hx) h
theorem atF [Rep α β] {x : Pion.FixedArray α} {i : Aeneas.Std.I32} {f : α → Result α'} {g : β → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F x a)
    (h : ∀ v w, Pion.FixedArray.get x i = .ok v → H.rep F v w → Refines Γ H (f v) (g w) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.FixedArray.get x i) f) (Rt.Array.get β a i >>= g) Q :=
  at_ (rep_fix.1 hx) h

variable [Plain β] {x : Pion.FixedArray β}
theorem atFP {i : Aeneas.Std.I32} {f : β → Result α'} {g : β → PionM β'} {Q : α' → β' → Heap → Prop}
    (hx : H.rep F x a) (h : ∀ v, Pion.FixedArray.get x i = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.FixedArray.get x i) f) (Rt.Array.get β a i >>= g) Q :=
  atP (rep_fix.1 hx) h
theorem atFPe {i j : Aeneas.Std.I32} {f : β → Result α'} {g : β → PionM β'} {Q : α' → β' → Heap → Prop}
    (hx : H.rep F x a) (hi : i = j) (h : ∀ v, Pion.FixedArray.get x i = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.FixedArray.get x i) f) (Rt.Array.get β a j >>= g) Q := hi ▸ atFP hx h
theorem setFP {i : Aeneas.Std.I32} {v : β} {f : Pion.FixedArray β → Result α'} {g : Unit → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F x a)
    (h : ∀ x' H', Pion.FixedArray.set x i v = .ok x' → Heap.To (.one a) H H' → H'.rep F x' a →
      Refines Γ H' (f x') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.FixedArray.set x i v) f) (Rt.Array.set β a i v >>= g) Q := by
  by_cases hi : Pion.inBounds i x.val.length
  · have e1 : Pion.FixedArray.set x i v = .ok ⟨x.val.set i.val.toNat v⟩ := by
      unfold Pion.FixedArray.set Pion.listSet; rw [if_pos hi]; exact rbind_ok _ _
    have e2 : Pion.Array.set x.arr i v = .ok ⟨x.val.set i.val.toNat v⟩ := by
      unfold Pion.Array.set Pion.listSet; rw [if_pos hi]; exact rbind_ok _ _
    have h' := setP (f := fun xs => f ⟨xs.val⟩) (g := g) (i := i) (x := v) (Q := Q) (Γ := Γ) (rep_fix.1 hx) fun xs' H' h1 h2 h3 => by
      rw [e2] at h1
      obtain rfl : _ = xs' := by simpa using h1
      exact h _ H' e1 h2 (rep_fix.2 h3)
    rw [e2, rbind_ok] at h'
    rw [e1, rbind_ok]; exact h'
  · have e1 : Pion.FixedArray.set x i v = .fail Aeneas.Std.Error.arrayOutOfBounds := by
      unfold Pion.FixedArray.set Pion.listSet; rw [if_neg hi]; exact Aeneas.Std.bind_tc_fail _ _
    have e2 : Pion.Array.set x.arr i v = .fail Aeneas.Std.Error.arrayOutOfBounds := by
      unfold Pion.Array.set Pion.listSet; rw [if_neg hi]; exact Aeneas.Std.bind_tc_fail _ _
    have h' := setP (f := fun xs => f ⟨xs.val⟩) (g := g) (i := i) (x := v) (Q := Q) (Γ := Γ) (rep_fix.1 hx) fun xs' H' h1 h2 h3 => by
      exact absurd (e2.symm.trans h1) (by simp)
    have e3 : Aeneas.Std.bind (Pion.Array.set x.arr i v) (fun xs => f ⟨xs.val⟩) = .fail Aeneas.Std.Error.arrayOutOfBounds := by
      rw [e2]; exact Aeneas.Std.bind_tc_fail _ _
    have e4 : Aeneas.Std.bind (Pion.FixedArray.set x i v) f = .fail Aeneas.Std.Error.arrayOutOfBounds := by
      rw [e1]; exact Aeneas.Std.bind_tc_fail _ _
    rw [e4]; rw [e3] at h'; exact h'
theorem makeF {n : Aeneas.Std.I32} {v : β} {r : Result α'} {g : Addr → PionM β'} {Q : α' → β' → Heap → Prop}
    (h : ∀ a H', H.From .none (.one a) → Heap.To .none H H' → H'.rep (.one a) (Pion.FixedArray.make n v) a →
      Refines Γ H' r (g a) Q) :
    Refines Γ H r (Rt.Array.make β n v >>= g) Q :=
  makeP fun a H' h1 h2 h3 => h a H' h1 h2 (rep_fix.2 h3)
end FixedArray

section Imm
theorem lenI {β : Type} {x : Pion.ImmArray β} {f : Aeneas.Std.I32 → Result α'} {m : PionM β'}
    {Q : α' → β' → Heap → Prop} (hl : x.val.length ≤ Rt.maxLen) (h : Refines Γ H (f (Rt.ImmArray.length x.val)) m Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.ImmArray.length x) f) m Q := by
  have he : Pion.ImmArray.length x = .ok (Rt.ImmArray.length x.val) := len_eq hl
  rw [he, rbind_ok]; exact h
theorem getI {β : Type} {x : Pion.ImmArray β} {i : Aeneas.Std.I32} {f : β → Result α'} {g : β → PionM β'}
    {Q : α' → β' → Heap → Prop} (h : ∀ v, Pion.ImmArray.get x i = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.ImmArray.get x i) f) (Rt.ImmArray.get x.val i >>= g) Q := nth h
theorem lenIB {x : Pion.ImmBytes} {f : Aeneas.Std.I32 → Result α'} {m : PionM β'}
    {Q : α' → β' → Heap → Prop} (hl : x.val.length ≤ Rt.maxLen) (h : Refines Γ H (f (Rt.ImmArray.length x.val)) m Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.ImmBytes.length x) f) m Q := by
  have he : Pion.ImmBytes.length x = .ok (Rt.ImmArray.length x.val) := len_eq hl
  rw [he, rbind_ok]; exact h
theorem getIB {x : Pion.ImmBytes} {i : Aeneas.Std.I32} {f : Aeneas.Std.U8 → Result α'}
    {g : Byte → PionM β'} {Q : α' → β' → Heap → Prop}
    (h : ∀ v, Pion.ImmBytes.get x i = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.ImmBytes.get x i) f) (Rt.ImmArray.get x.val i >>= g) Q := nth h
/-- The elements have cells. -/
theorem getIR {β : Type} [Rep α β] {x : Pion.ImmArray α} {y : List β} {i : Aeneas.Std.I32} {f : α → Result α'} {g : β → PionM β'}
    {Q : α' → β' → Heap → Prop} (h0 : H.rep F x y)
    (h : ∀ v w, Pion.ImmArray.get x i = .ok v → H.rep F v w → Refines Γ H (f v) (g w) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.ImmArray.get x i) f) (Rt.ImmArray.get y i >>= g) Q := by
  have hx : List.Forall₂ (Rep.rel H F) x.val y ∧ y.length ≤ Rt.maxLen := h0.rel
  have e := hx.1.length_eq
  unfold Rt.ImmArray.get Rt.nth Rt.index
  by_cases hi : 0 ≤ i.val ∧ i.val < y.length
  · have hk : i.val.toNat < y.length := by omega
    have hk' : i.val.toNat < x.val.length := by omega
    have he : Pion.ImmArray.get x i = .ok x.val[i.val.toNat] := by
      unfold Pion.ImmArray.get Pion.listGet
      rw [dif_pos (by rw [e]; simpa only [Pion.inBounds] using hi)]; rfl
    rw [he]
    simp only [if_pos hi, pionM_pure_bind, List.getElem?_eq_getElem hk, rbind_ok]
    exact h _ _ he ⟨List.Forall₂.get hx.1 hk' hk, h0.dom⟩
  · simp only [if_neg hi, Rt.oob, panic_bind]
    exact panic
theorem to_immR {β : Type} [Codec β] [Rep α β] {xs : Pion.Array α} {r : Result α'} {g : List β → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a)
    (h : ∀ ys : List β, H.rep F (Pion.ImmArray.from_array xs) ys → Refines Γ H r (g ys) Q) :
    Refines Γ H r (Rt.Array.to_imm β a >>= g) Q := by
  obtain ⟨_, ys, h1, h2, h3⟩ := hx.rel
  exact load h1 (h ys ⟨⟨h2.imp fun _ _ => Rep.mono fun _ hl => hl.1, h3⟩, hx.dom⟩)
theorem lenIR {β : Type} [Rep α β] {x : Pion.ImmArray α} {y : List β} {f : Aeneas.Std.I32 → Result α'} {m : PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F x y) (h : Refines Γ H (f (Rt.ImmArray.length y)) m Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.ImmArray.length x) f) m Q := by
  have h1 : List.Forall₂ (Rep.rel H F) x.val y ∧ y.length ≤ Rt.maxLen := hx.rel
  have e : Rt.ImmArray.length x.val = Rt.ImmArray.length y := by unfold Rt.ImmArray.length; rw [h1.1.length_eq]
  exact lenI (h1.1.length_eq ▸ h1.2) (e ▸ h)
end Imm

/-- The length of a string. -/
theorem lenS {x : String} {f : Aeneas.Std.I32 → Result α'} {m : PionM β'} {Q : α' → β' → Heap → Prop}
    (hl : x.utf8ByteSize ≤ Rt.maxLen) (h : Refines Γ H (f (Rt.String.length (Str.lit x))) m Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.String.length x) f) m Q := by
  have he : Pion.String.length x = .ok (Rt.String.length (Str.lit x)) := by
    unfold Rt.String.length; rw [lit_len]; exact len_eq hl
  rw [he, rbind_ok]; exact h

/-- A new array of elements that have no cells, but are not the same on both sides. -/
theorem litR {β : Type} [Codec β] [Rep α β] {xs : List α} {ys : List β} {r : Result α'} {g : Addr → PionM β'}
    {Q : α' → β' → Heap → Prop} (hr : List.Forall₂ (Rep.rel H .none) xs ys) (hl : ys.length ≤ Rt.maxLen)
    (h : ∀ a H', H.From .none (.one a) → Heap.To .none H H' → H'.rep (.one a) (Pion.Array.ofList xs) a → Refines Γ H' r (g a) Q) :
    Refines Γ H r (Rt.Array.lit β ys >>= g) Q := by
  refine alloc fun a hn => h a _ (fun l hl => .inr (hl ▸ hn)) (Heap.put_new hn) ⟨⟨rfl, ys, Heap.at_put_same, ?_, hl⟩, ?_⟩
  · exact hr.imp fun _ _ h => Rep.mono (fun _ h => h.elim) (Rep.frame (fun _ h => h.elim) h)
  · rintro l rfl
    unfold Heap.put; rw [LawfulPartialMap.get?_insert_eq rfl]; exact Option.some_ne_none _
section Map
variable {κ ν : Type} [Codec κ] [Codec ν] [Plain κ] [Plain ν] {x : Pion.Map κ ν} {r : Result α'} {Q : α' → β' → Heap → Prop}
theorem newM {g : Addr → PionM β'}
    (h : ∀ a H', H.From .none (.one a) → Heap.To .none H H' → H'.rep (.one a) (Pion.Map.new : Pion.Map κ ν) a → Refines Γ H' r (g a) Q) :
    Refines Γ H r (Rt.Map.new κ ν >>= g) Q := by
  refine allocT fun a H' h1 h2 h3 => h a H' h1 h2 ⟨⟨rfl, h3, List.nodup_nil⟩, ?_⟩
  rintro l rfl
  unfold Heap.at at h3; rw [h3]; exact Option.some_ne_none _
variable [BEq κ] [PlainKey κ]
theorem getM {k : κ} {g : Option ν → PionM β'} (hx : H.rep F x a) (h : Refines Γ H r (g (Pion.Map.get x k)) Q) :
    Refines Γ H r (Rt.Map.get κ ν a k >>= g) Q := by
  unfold Rt.Map.get
  rw [pionM_bind_assoc]
  refine load hx.rel.2.1 ?_
  rw [pionM_pure_bind, map_find]; exact h
theorem containsM {k : κ} {g : Bool → PionM β'} (hx : H.rep F x a) (h : Refines Γ H r (g (Pion.Map.contains x k)) Q) :
    Refines Γ H r (Rt.Map.contains κ ν a k >>= g) Q := by
  unfold Rt.Map.contains
  rw [pionM_bind_assoc]
  refine load hx.rel.2.1 ?_
  rw [pionM_pure_bind, map_find]; exact h
theorem setM [LawfulBEq κ] {k : κ} {v : ν} {g : Unit → PionM β'} (hx : H.rep F x a)
    (h : ∀ H', Heap.To (.one a) H H' → H'.rep F (Pion.Map.set x k v) a → Refines Γ H' r (g ()) Q) :
    Refines Γ H r (Rt.Map.set κ ν a k v >>= g) Q := by
  obtain ⟨h0, h1, h2⟩ := hx.rel
  unfold Rt.Map.set
  rw [pionM_bind_assoc]
  refine load h1 ?_
  rw [pionM_bind_assoc]
  unfold Rt.fits
  split
  · rw [pionM_pure_bind]
    obtain ⟨e, h3, _⟩ := map_put h2 k v
    refine storeT h1 fun H' t1 t2 => h H' t1 ⟨⟨h0, ?_, h3⟩, fun l hl => t1.dom l (hx.dom l hl)⟩
    rw [e] at t2; exact t2
  · rw [panic_bind]; exact panic
end Map
end Refines
end PionLean.Sem
