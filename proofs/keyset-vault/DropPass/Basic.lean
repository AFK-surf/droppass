import Px.DroppassProfile4

/-! The compiler emits interaction trees. A pure guard must return the claimed
value immediately. This equality rules out hidden reads, writes and divergence. -/
open PionLean.Sem Aeneas.Data.Coinductive

namespace DropPass

@[simp] theorem returns_eq {α : Type} {x y : α} :
    (pure x : PionM α) = pure y ↔ x = y := by
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  change ITree.ret (E := PionE) x = ITree.ret y at h
  have hu := congrArg ITree.unfold h
  simp only [PionLean.Sem.unfold_ret] at hu
  exact ITreeF.ret.inj hu

@[simp] theorem str_ne (a b : Str) : Rt.eq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Rt.eq_iff]

@[simp] theorem ret_bind {α β : Type} (x : α) (f : α → PionM β) :
    (ITree.ret x >>= f) = f x := PionLean.Sem.itree_ret_bind x f

@[simp] theorem value_eq {a b : Aeneas.Std.U64} : a.val = b.val ↔ a = b :=
  ⟨Aeneas.Std.UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩

end DropPass
