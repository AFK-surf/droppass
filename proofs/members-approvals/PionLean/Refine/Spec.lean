import PionLean.Refine.Rep
/-! What a proof about the model says about the program that refines it. -/
open Aeneas Aeneas.Std
namespace PionLean.Sem.Refines
variable {Γ : Ctx} {α β : Type} [Codec β] {H : Heap} {r : Result α} {m : PionM β}

theorem spec {Q : α → β → Heap → Prop} {P : α → Prop} (h : Refines Γ H r m Q) (hs : r ⦃ x => P x ⦄) :
    Triple Γ m H fun b H' => ∃ a, P a ∧ Q a b H' := by
  refine Triple.mono h ?_
  rintro b H' ⟨a, rfl, hq⟩
  exact ⟨a, by simpa using hs, hq⟩

theorem okInj {a b : α} (h : (.ok a : Result α) = .ok b) : a = b := by simpa using h

/-- A result with no heap part is the one of the model. -/
theorem same {r : Result β} [Rep β β] {S T : Locs} (h : Refines Γ H r m (Ok S T H))
    (e : ∀ {H : Heap} {F : Locs} {a b : β}, Rep.rel H F a b → a = b := by exact fun h => h) :
    Triple Γ m H fun b H' => Heap.To S H H' ∧ r = .ok b := by
  refine Triple.mono h ?_
  rintro b H' ⟨a, rfl, hq⟩
  obtain ⟨_, hr, _⟩ := hq.res
  obtain rfl : a = b := e hr.rel
  exact ⟨hq.heap, rfl⟩
end PionLean.Sem.Refines
