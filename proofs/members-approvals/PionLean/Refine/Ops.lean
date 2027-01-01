import PionLean.Refine.Step
/-! Shifts, divisions and `Array.swap`. -/
namespace PionLean.Sem
open Aeneas.Std (Result I32 I64 U32 U64)

theorem Rt.eq_beq {α : Type} [Codec α] [BEq α] [LawfulBEq α] {a b : α} : Rt.eq a b = (a == b) := by
  rw [Bool.eq_iff_iff, Rt.eq_iff, beq_iff_eq]

/-! ### Shifts: the model always has the value that the program computes -/
theorem shr64 {x k : U64} : Pion.U64.shr x k = .ok (uShr 64 x k.bv) := rfl
theorem shl64 {x k : U64} : Pion.U64.shl x k = .ok (uShl 64 x k.bv) := rfl
theorem shr64i {x : U64} {k : I32} : Pion.U64.shr_i32 x k = .ok (uShr 64 x k.bv) := rfl
theorem shl64i {x : U64} {k : I32} : Pion.U64.shl_i32 x k = .ok (uShl 64 x k.bv) := rfl
theorem sar64i {x : I64} {k : I32} : Pion.I64.shr_i32 x k = .ok (iShr 64 x k.bv) := rfl
theorem sal64i {x : I64} {k : I32} : Pion.I64.shl_i32 x k = .ok (iShl 64 x k.bv) := rfl
theorem shr32 {x k : U32} : Pion.U32.shr x k = .ok (uShr 32 x k.bv) := rfl
theorem shl32 {x k : U32} : Pion.U32.shl x k = .ok (uShl 32 x k.bv) := rfl
theorem shr32i {x : U32} {k : I32} : Pion.U32.shr_i32 x k = .ok (uShr 32 x k.bv) := rfl
theorem shl32i {x : U32} {k : I32} : Pion.U32.shl_i32 x k = .ok (uShl 32 x k.bv) := rfl
theorem sar32 {x k : I32} : Pion.I32.shr x k = .ok (iShr 32 x k.bv) := rfl
theorem sal32 {x k : I32} : Pion.I32.shl x k = .ok (iShl 32 x k.bv) := rfl

theorem Refines.val {Γ : Ctx} {α β : Type} [Codec β] {H : Heap} {Q : α → β → Heap → Prop} {r : Result α} {a : α}
    {m : PionM β} (he : r = .ok a) (h : Refines Γ H (.ok a) m Q) : Refines Γ H r m Q := he ▸ h
theorem Refines.valB {Γ : Ctx} {α α' β : Type} [Codec β] {H : Heap} {Q : α' → β → Heap → Prop} {r : Result α} {a : α}
    {f : α → Result α'} {m : PionM β} (he : r = .ok a) (h : Refines Γ H (f a) m Q) :
    Refines Γ H (Aeneas.Std.bind r f) m Q := by rw [he, rbind_ok]; exact h

/-! ### Divisions -/
open Aeneas.Std (IScalar UScalar IScalarTy UScalarTy)

/-- What a signed division needs, without which the program has no meaning at all. The tactic `pdiv` proves it:
for a constant divisor here, and for others by what a proof adds to it with `macro_rules`. -/
abbrev DivOk {ty : IScalarTy} (x y : IScalar ty) : Prop :=
  y.bv ≠ 0 ∧ ¬ (x.bv = BitVec.intMin ty.numBits ∧ y.bv = BitVec.allOnes ty.numBits)

syntax "pdiv" : tactic
macro_rules | `(tactic| pdiv) => `(tactic| assumption)
macro_rules | `(tactic| pdiv) => `(tactic| exact (by decide : _ ≠ _))
macro_rules | `(tactic| pdiv) => `(tactic| exact ⟨by decide, fun h => absurd h.2 (by decide)⟩)

theorem Refines.div {Γ : Ctx} {α γ β' : Type} [Codec β'] {H : Heap} {Q : α → β' → Heap → Prop} {r : Result γ} {n : PionM γ}
    {v : γ} {f : γ → Result α} {g : γ → PionM β'} (he : r = .ok v) (he' : n = pure v)
    (h : ∀ v, r = .ok v → Refines Γ H (f v) (g v) Q) : Refines Γ H (Aeneas.Std.bind r f) (n >>= g) Q := by
  rw [he', pionM_pure_bind, he, rbind_ok]; exact h v he

theorem ival_ne {ty : IScalarTy} {y : IScalar ty} (h : y.bv ≠ 0) : y.val ≠ 0 := fun e =>
  h (BitVec.eq_of_toInt_eq (by rw [show y.bv.toInt = y.val from rfl, e]; simp))
theorem iDiv_ok {ty : IScalarTy} {x y : IScalar ty} (h : y.bv ≠ 0)
    (h' : ¬ (x.bv = BitVec.intMin ty.numBits ∧ y.bv = BitVec.allOnes ty.numBits)) :
    iDiv x y = pure ⟨x.bv.sdiv y.bv⟩ ∧ iRem x y = pure ⟨x.bv.srem y.bv⟩ := by
  unfold iDiv iRem
  simp only [if_neg (show ¬ (y.bv == 0) = true by simpa using h),
    if_neg (show ¬ (x.bv == BitVec.intMin ty.numBits && y.bv == BitVec.allOnes ty.numBits) = true by simpa using h'), and_self]
theorem uDiv_ok {ty : UScalarTy} {x y : UScalar ty} (h : y.bv ≠ 0) :
    uDiv x y = pure ⟨x.bv.udiv y.bv⟩ ∧ uRem x y = pure ⟨x.bv.umod y.bv⟩ := by
  unfold uDiv uRem
  simp only [if_neg (show ¬ (y.bv == 0) = true by simpa using h), and_self]
theorem uval_ne {ty : UScalarTy} {y : UScalar ty} (h : y.bv ≠ 0) : y.val ≠ 0 := fun e =>
  h (BitVec.eq_of_toNat_eq (by rw [show y.bv.toNat = y.val from rfl, e]; simp))

theorem ovf32 {x y : I32} (h : ¬ (x.bv = BitVec.intMin 32 ∧ y.bv = BitVec.allOnes 32)) : ¬ (x.val = -2147483648 ∧ y.val = -1) := by
  rintro ⟨h1, h2⟩
  refine h ⟨BitVec.eq_of_toInt_eq ?_, BitVec.eq_of_toInt_eq ?_⟩
  · rw [show x.bv.toInt = x.val from rfl, h1]; decide
  · rw [show y.bv.toInt = y.val from rfl, h2]; decide
theorem irem32 {x y : I32} (h : y.bv ≠ 0) : (x % y : Result _) = .ok ⟨x.bv.srem y.bv⟩ := by
  show IScalar.rem x y = _
  unfold IScalar.rem; rw [if_pos (by simpa using ival_ne h)]
theorem idiv32 {x y : I32} (h : y.bv ≠ 0) (h' : ¬ (x.bv = BitVec.intMin 32 ∧ y.bv = BitVec.allOnes 32)) :
    (x / y : Result _) = .ok ⟨x.bv.sdiv y.bv⟩ := by
  show IScalar.div x y = _
  have := ovf32 h'
  unfold IScalar.div
  rw [if_pos (by simpa using ival_ne h), if_pos]
  intro hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact this ⟨hc.1.trans (by first | (rw [IScalar.min_def]; norm_num [IScalarTy.numBits]; done) | (rw [IScalar.min_def]; decide) | (rw [IScalar.min_def]; trace_state; rfl)), hc.2⟩
theorem ovf64 {x y : I64} (h : ¬ (x.bv = BitVec.intMin 64 ∧ y.bv = BitVec.allOnes 64)) : ¬ (x.val = -9223372036854775808 ∧ y.val = -1) := by
  rintro ⟨h1, h2⟩
  refine h ⟨BitVec.eq_of_toInt_eq ?_, BitVec.eq_of_toInt_eq ?_⟩
  · rw [show x.bv.toInt = x.val from rfl, h1]; decide
  · rw [show y.bv.toInt = y.val from rfl, h2]; decide
theorem irem64 {x y : I64} (h : y.bv ≠ 0) : (x % y : Result _) = .ok ⟨x.bv.srem y.bv⟩ := by
  show IScalar.rem x y = _
  unfold IScalar.rem; rw [if_pos (by simpa using ival_ne h)]
theorem idiv64 {x y : I64} (h : y.bv ≠ 0) (h' : ¬ (x.bv = BitVec.intMin 64 ∧ y.bv = BitVec.allOnes 64)) :
    (x / y : Result _) = .ok ⟨x.bv.sdiv y.bv⟩ := by
  show IScalar.div x y = _
  have := ovf64 h'
  unfold IScalar.div
  rw [if_pos (by simpa using ival_ne h), if_pos]
  intro hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact this ⟨hc.1.trans (by first | (rw [IScalar.min_def]; norm_num [IScalarTy.numBits]; done) | (rw [IScalar.min_def]; decide) | (rw [IScalar.min_def]; trace_state; rfl)), hc.2⟩

namespace Refines
variable {Γ : Ctx} {α' β' : Type} [Codec β'] {H : Heap} {Q : α' → β' → Heap → Prop}
theorem div32 {x y : I32} {f : I32 → Result α'} {g : I32 → PionM β'} (hd : DivOk x y)
    (h : ∀ v, Pion.I32.div x y = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.I32.div x y) f) (iDiv x y >>= g) Q :=
  div (idiv32 hd.1 hd.2) (iDiv_ok hd.1 hd.2).1 h
theorem rem32 {x y : I32} {f : I32 → Result α'} {g : I32 → PionM β'} (hd : DivOk x y)
    (h : ∀ v, Pion.I32.rem x y = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.I32.rem x y) f) (iRem x y >>= g) Q :=
  div (by unfold Pion.I32.rem; rw [if_neg (ovf32 hd.2)]; exact irem32 hd.1) (iDiv_ok hd.1 hd.2).2 h
theorem div64 {x y : I64} {f : I64 → Result α'} {g : I64 → PionM β'} (hd : DivOk x y)
    (h : ∀ v, Pion.I64.div x y = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.I64.div x y) f) (iDiv x y >>= g) Q :=
  div (idiv64 hd.1 hd.2) (iDiv_ok hd.1 hd.2).1 h
theorem rem64 {x y : I64} {f : I64 → Result α'} {g : I64 → PionM β'} (hd : DivOk x y)
    (h : ∀ v, Pion.I64.rem x y = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.I64.rem x y) f) (iRem x y >>= g) Q :=
  div (by unfold Pion.I64.rem; rw [if_neg (ovf64 hd.2)]; exact irem64 hd.1) (iDiv_ok hd.1 hd.2).2 h
theorem udiv32 {x y : U32} {f : U32 → Result α'} {g : U32 → PionM β'} (hd : y.bv ≠ 0)
    (h : ∀ v, Pion.U32.div x y = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.U32.div x y) f) (uDiv x y >>= g) Q :=
  div (by
    show UScalar.div x y = _
    unfold UScalar.div; rw [if_pos (by first | simpa using hd | simpa using uval_ne hd)]) (uDiv_ok hd).1 h
theorem urem32 {x y : U32} {f : U32 → Result α'} {g : U32 → PionM β'} (hd : y.bv ≠ 0)
    (h : ∀ v, Pion.U32.rem x y = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.U32.rem x y) f) (uRem x y >>= g) Q :=
  div (by
    show UScalar.rem x y = _
    unfold UScalar.rem; rw [if_pos (by first | simpa using hd | simpa using uval_ne hd)]) (uDiv_ok hd).2 h
theorem udiv64 {x y : U64} {f : U64 → Result α'} {g : U64 → PionM β'} (hd : y.bv ≠ 0)
    (h : ∀ v, Pion.U64.div x y = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.U64.div x y) f) (uDiv x y >>= g) Q :=
  div (by
    show UScalar.div x y = _
    unfold UScalar.div; rw [if_pos (by first | simpa using hd | simpa using uval_ne hd)]) (uDiv_ok hd).1 h
theorem urem64 {x y : U64} {f : U64 → Result α'} {g : U64 → PionM β'} (hd : y.bv ≠ 0)
    (h : ∀ v, Pion.U64.rem x y = .ok v → Refines Γ H (f v) (g v) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.U64.rem x y) f) (uRem x y >>= g) Q :=
  div (by
    show UScalar.rem x y = _
    unfold UScalar.rem; rw [if_pos (by first | simpa using hd | simpa using uval_ne hd)]) (uDiv_ok hd).2 h
/-- A division whose result is the result of the function. -/
theorem divT {α β' : Type} [Codec β'] {Q : α → β' → Heap → Prop} {r : Result α} {n : PionM β'}
    (h : Refines Γ H r (n >>= pure) Q) : Refines Γ H r n Q := by
  simpa only [bind_pure] using h

section
variable {α β : Type} [Codec β] {a : Addr} {i j : I32}
theorem swap {R : α → β → Prop} {xs : Pion.Array α} {f : Pion.Array α → Result α'} {g : Unit → PionM β'}
    (hx : H.Arr R a xs)
    (h : ∀ xs' (ys : List β), Pion.Array.swap xs i j = .ok xs' → Heap.Arr (H.put a ys) R a xs' →
      Refines Γ (H.put a ys) (f xs') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.swap xs i j) f) (Rt.Array.swap β a i j >>= g) Q := by
  obtain ⟨ys, hy, hr, hl⟩ := hx
  unfold Rt.Array.swap
  simp only [pionM_bind_assoc]
  refine load hy ?_
  unfold Rt.nth Rt.index
  by_cases hi : 0 ≤ i.val ∧ i.val < ys.length
  · have ki : i.val.toNat < ys.length := by omega
    have ki' : i.val.toNat < xs.val.length := by rw [hr.length_eq]; exact ki
    by_cases hj : 0 ≤ j.val ∧ j.val < ys.length
    · have kj : j.val.toNat < ys.length := by omega
      have kj' : j.val.toNat < xs.val.length := by rw [hr.length_eq]; exact kj
      have he : Pion.Array.swap xs i j =
          .ok ⟨(xs.val.set i.val.toNat xs.val[j.val.toNat]).set j.val.toNat xs.val[i.val.toNat]⟩ := by
        unfold Pion.Array.swap Pion.listSwap Pion.listGet
        rw [dif_pos (by simp only [Pion.inBounds]; rw [hr.length_eq]; exact hi),
          dif_pos (by simp only [Pion.inBounds]; rw [hr.length_eq]; exact hj)]
        first | (simp only [rbind_ok, List.get_eq_getElem]; done) | (simp only [rbind_ok, List.get_eq_getElem]; rfl) | simp
      rw [he]
      simp only [if_pos hi, if_pos hj, pionM_pure_bind, List.getElem?_eq_getElem ki, List.getElem?_eq_getElem kj, rbind_ok]
      refine store hy (h _ _ he ⟨_, Heap.at_put_same, ?_, by simpa using hl⟩)
      exact forall₂_set (forall₂_set hr (hr.get kj' kj) _) (hr.get ki' ki) _
    · simp only [if_pos hi, if_neg hj, pionM_pure_bind, List.getElem?_eq_getElem ki, Rt.oob, panic_bind]
      exact panic
  · simp only [if_neg hi, Rt.oob, panic_bind]
    exact panic

/-- The elements change places, so the array owns the cells that it did. -/
theorem swap_ [Rep α β] {F : Locs} {xs : Pion.Array α} {f : Pion.Array α → Result α'} {g : Unit → PionM β'}
    (hx : H.rep F xs a)
    (h : ∀ xs' H', Pion.Array.swap xs i j = .ok xs' → Heap.To (.one a) H H' → H'.rep F xs' a →
      Refines Γ H' (f xs') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.swap xs i j) f) (Rt.Array.swap β a i j >>= g) Q := by
  refine swap (toArr hx) ?_
  rintro xs' ys he ⟨zs, h1, h2, h3⟩
  refine h _ _ he Heap.put_to ⟨⟨hx.rel.1, zs, h1, h2.imp fun _ _ => Rep.frame ?_, h3⟩, ?_⟩
  · intro l hl; exact Iris.Std.LawfulPartialMap.get?_insert_ne hl.2.symm
  · intro l hl; exact Heap.put_to.dom l (hx.dom l hl)
end
end Refines
end PionLean.Sem
