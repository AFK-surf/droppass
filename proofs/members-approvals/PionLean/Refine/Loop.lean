import PionLean.Sem.Tactics

namespace PionLean.Sem
open Aeneas.Data.Coinductive
open Iris Iris.BI Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.Std

/-- Rounds of a loop that do nothing but choose the next one, for ever, are `div`. -/
theorem iter_silent {σ ρ : Type 0} {body : σ → PionM (σ ⊕ ρ)} (P : σ → Prop)
    (h : ∀ s, P s → ∃ s', P s' ∧ body s = ITree.ret (.inl s')) :
    ∀ s, P s → ITree.iter body s = ITree.div := by
  intro s hs
  apply ITree.le_div_is_div
  revert s
  refine ITree.iter.fixpoint_induct body
    (fun f => ∀ s, P s → Lean.Order.PartialOrder.rel (f s) ITree.div) ?_ ?_
  · refine Lean.Order.admissible_pi_apply (fun s x => P s → Lean.Order.PartialOrder.rel x ITree.div) ?_
    intro s c hc hx hs
    exact Lean.Order.csup_le hc fun y hy => hx y hy hs
  · intro f hf s hs
    obtain ⟨s', hs', hb⟩ := h s hs
    simpa only [hb, Bind.bind, itree_ret_bind] using hf s' hs'

theorem liftVal_toVal_none {α : Type 0} [Codec α] {m : PionM α} (h : ∀ a, m ≠ ITree.ret a) :
    toVal (liftVal m) = none := by
  unfold liftVal
  cases m using ITree.cases with
  | ret r => exact absurd rfl (h r)
  | div => rw [itree_div_bind]; simp
  | vis i k => rw [itree_vis_bind]; simp

section
variable {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF]
local bi (IProp GF)

theorem wpM_def {α : Type 0} [Codec α] (m : PionM α) (Ψ : α → IProp GF) :
    wpM m Ψ = iprop(WP (liftVal m) @ Stuckness.NotStuck ; ⊤ {{ v, ∃ a : α, ⌜v = Codec.encode a⌝ ∗ Ψ a }}) := rfl

theorem wpM_ret_inv {α : Type 0} [Codec α] (a : α) (Ψ : α → IProp GF) :
    wpM (ITree.ret a) Ψ ⊢ |={⊤}=> Ψ a := by
  unfold wpM liftVal
  rw [itree_ret_bind]
  refine (wp_value_fupd' (v := Codec.encode a)).1.trans ?_
  iintro H
  imod H with ⟨%b, %hb, H⟩
  imodintro
  cases Codec.encode_inj hb
  iexact H

theorem fupd_wpM {α : Type 0} [Codec α] (m : PionM α) (Ψ : α → IProp GF) :
    (|={⊤}=> wpM m Ψ) ⊢ wpM m Ψ := by
  unfold wpM; exact fupd_wp

/-- Partial correctness of a loop: `I` holds before every round. -/
theorem loopM_wp {σ ρ : Type 0} [Codec σ] [Codec ρ] (I : σ → IProp GF) (Post : ρ → IProp GF)
    (body : σ → PionM (σ ⊕ ρ))
    (hstep : ∀ s, I s ⊢ wpM (body s) fun r => match r with
      | .inl s' => I s'
      | .inr y => Post y) :
    ∀ s, I s ⊢ wpM (loopM body s) Post := by
  have key : ⊢ (□ ∀ s, I s -∗ wpM (loopM body s) Post : IProp GF) := by
    iloeb as IH
    imodintro
    iintro %s HI
    by_cases hP : ∃ n : Nat, ∃ f : Nat → σ, f 0 = s ∧ (∀ i < n, body (f i) = ITree.ret (.inl (f (i + 1)))) ∧
        ¬ ∃ s', body (f n) = ITree.ret (.inl s')
    · obtain ⟨n, f, h0, hn, hlast⟩ := hP
      induction n generalizing s f with
      | succ n ih =>
        have hb := hn 0 (by omega)
        rw [h0] at hb
        have hu : loopM body s = loopM body (f 1) := by
          conv => lhs; unfold loopM; rw [ITree.iter]
          rw [hb]; exact itree_ret_bind _ _
        rw [hu]
        iapply fupd_wpM
        have h1 := (hstep s).trans (hb ▸ wpM_ret_inv _ _)
        imod h1 $$ HI with HI
        imodintro
        exact ih (f 1) (fun i => f (i + 1)) rfl (fun i hi => hn (i + 1) (by omega)) hlast
      | zero =>
        rw [h0] at hlast
        unfold loopM
        rw [ITree.iter]
        by_cases hr : ∃ y, body s = ITree.ret (.inr y)
        · obtain ⟨y, hy⟩ := hr
          have h1 := (hstep s).trans (hy ▸ wpM_ret_inv _ _)
          rw [hy, itree_ret_bind]
          iapply fupd_wpM
          imod h1 $$ HI with HI
          imodintro
          iapply wpM_ret y Post $$ HI
        · have hv : toVal (liftVal (body s)) = none := liftVal_toVal_none fun a ha => by
            cases a with
            | inl s' => exact hlast ⟨s', ha⟩
            | inr y => exact hr ⟨y, ha⟩
          have hs : I s ⊢ WP (liftVal (body s)) @ Stuckness.NotStuck ; ⊤ {{ v, ∃ r : σ ⊕ ρ,
              ⌜v = Codec.encode r⌝ ∗ match r with | .inl s' => I s' | .inr y => Post y }} := hstep s
          iapply wpM_bind
          conv => rhs; unfold wpM
          iapply wp_wand $$ [IH HI]
          · iapply wp_frame_step_l' hv LawfulSet.subset_refl
            isplitl [IH]
            · iexact IH
            · iapply hs $$ HI
          iintro %v ⟨#IH, %a, %hv, H⟩
          iexists a
          isplitr
          · ipureintro; exact hv
          cases a with
          | inl s' => isimp only []; rw [← wpM_def]; iapply IH $$ H
          | inr y => isimp only []; rw [← wpM_def]; iapply wpM_ret y Post $$ H
    · have hd : ITree.iter body s = ITree.div := by
        refine iter_silent (fun t => ¬ ∃ n : Nat, ∃ f : Nat → σ, f 0 = t ∧
          (∀ i < n, body (f i) = ITree.ret (.inl (f (i + 1)))) ∧
          ¬ ∃ s', body (f n) = ITree.ret (.inl s')) ?_ s hP
        intro t ht
        have h1 : ∃ s', body t = ITree.ret (.inl s') := by
          by_contra hc
          exact ht ⟨0, fun _ => t, rfl, by simp, hc⟩
        obtain ⟨s', hs'⟩ := h1
        refine ⟨s', ?_, hs'⟩
        rintro ⟨n, f, h0, hn, hl⟩
        refine ht ⟨n + 1, fun i => if i = 0 then t else f (i - 1), rfl, ?_, by simpa using hl⟩
        intro i hi
        cases i with
        | zero => simpa [h0] using hs'
        | succ i => simpa using hn i (by omega)
      unfold loopM wpM liftVal
      rw [hd, itree_div_bind]
      iapply wp_div
      itrivial
  intro s
  iintro HI
  iapply key $$ HI

end
end PionLean.Sem
#print axioms PionLean.Sem.loopM_wp
