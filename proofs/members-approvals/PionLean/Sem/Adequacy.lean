/-
Iris-free adequacy theorems for Pion's operational semantics.
All entry points are polymorphic over any ghost-functor bundle `GF` satisfying
`[PionGpreS .hasLC GF]` (with `PionS` as the default concrete instance), so proofs
using additional user ghost state can export plain Lean conclusions directly.
Provides safety + postcondition (`pion_adequate`, `pion_adequate_tid`), every-step
external trace invariants (`pion_trace_invariant_adequacy`,
`pion_trace_invariant_adequacy_tid`), and strong normalization + result termination
adequacy (`pion_total_adequate`, `pion_total_adequate_tid`,
`pion_terminates_with_result`).
-/

import Iris.ProgramLogic.Adequacy
import Iris.ProgramLogic.TotalAdequacy
import PionLean.Sem.Logic

namespace PionLean.Sem

open Aeneas.Data.Coinductive
open Iris Iris.BI Iris.ProgramLogic Iris.ProgramLogic.Language Iris.ProgramLogic.Language.Notation
open Iris.Std Iris.Algebra

/-! ## 1. Polymorphic ghost-state initialization (`[PionGpreS .hasLC GF]`) -/

/-- Construct a concrete `PionGS` from `hInv`, ghost map names, and `ct` so that
    `invGS` and `ct` remain definitionally transparent for adequacy proofs. -/
abbrev mkPionGS {GF : BundledGFunctors} [hPre : PionGpreS .hasLC GF]
    (hInv : InvGS_gen .hasLC GF)
    (γh γr γw γe γt γcb γtid : GName) (ct : CodeTable) : PionGS .hasLC GF where
  invGS := hInv
  heapG := hPre.heapG
  readG := hPre.readG
  exposedG := hPre.exposedG
  traceG := hPre.traceG
  cbG := hPre.cbG
  tidG := hPre.tidG
  tokenG := hPre.tokenG
  heapName := γh
  readName := γr
  writeName := γw
  exposedName := γe
  traceName := γt
  cbName := γcb
  tidName := γtid
  ct := ct

/-- Initialize `PionGS` for any `[PionGpreS .hasLC GF]` from an empty heap, empty
    callback list, and `nextTid = 0`, yielding `stateInterp`, `traceIs t0`,
    `noCallbacks`, and the main thread's exclusive `tidToken 0`. -/
theorem pion_init_empty {GF : BundledGFunctors} [hPre : PionGpreS .hasLC GF]
    (hInv : InvGS_gen .hasLC GF) (t0 : Trace) (ct : CodeTable) :
    ⊢ |==> ∃ (γh γr γw γe γt γcb γtid : GName),
        @stateInterp _ _ _ (@instPionStateInterp .hasLC GF (mkPionGS hInv γh γr γw γe γt γcb γtid ct))
          ⟨∅, t0, [], ct, 0⟩ 0 [] 0 ∗
        @traceIs .hasLC GF (mkPionGS hInv γh γr γw γe γt γcb γtid ct) t0 ∗
        @noCallbacks .hasLC GF (mkPionGS hInv γh γr γw γe γt γcb γtid ct) ∗
        @tidToken .hasLC GF (mkPionGS hInv γh γr γw γe γt γcb γtid ct) 0 := by
  let : GhostMapG GF Nat HeapSlot PionMapF := hPre.heapG
  let : GhostMapG GF Nat (Loc × DFrac × HeapSlot) PionMapF := hPre.readG
  let : GhostMapG GF Nat ShapeRel PionMapF := hPre.exposedG
  let : GhostMapG GF Nat Trace PionMapF := hPre.traceG
  let : GhostMapG GF Nat (List CallbackEntry) PionMapF := hPre.cbG
  let : GhostMapG GF Nat Unit PionMapF := hPre.tidG
  let : TokenG GF := hPre.tokenG
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := HeapSlot) (H := PionMapF) with ⟨%γh, Hgh⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Loc × DFrac × HeapSlot) (H := PionMapF) with ⟨%γr, HrA⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := HeapSlot) (H := PionMapF) with ⟨%γw, HwA⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := ShapeRel) (H := PionMapF) with ⟨%γe, HexpA⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Trace) (H := PionMapF) with ⟨%γt, HtrA⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := List CallbackEntry) (H := PionMapF) with ⟨%γcb, HcbA⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) (H := PionMapF) with ⟨%γtid, HtidA⟩
  imod ghost_map_insert 0 t0 (LawfulPartialMap.get?_empty (M := PionMapF) 0) $$ HtrA with ⟨HtrA, Htr⟩
  imod ghost_map_insert 0 ([] : List CallbackEntry) (LawfulPartialMap.get?_empty (M := PionMapF) 0) $$ HcbA
    with ⟨HcbA, Hcb⟩
  imod ghost_map_insert 0 () (LawfulPartialMap.get?_empty (M := PionMapF) 0) $$ HtidA
    with ⟨HtidA, Htid0⟩
  imodintro
  iexists γh, γr, γw, γe, γt, γcb, γtid
  isplitl [HtrA HcbA HtidA Hgh HrA HwA HexpA]
  · isimp [stateInterp]
    isplitr; · ipureintro; rfl
    iframe HtrA HcbA
    isplitl [HtidA]
    · iexists (Iris.Std.insert (∅ : PionMapF Unit) 0 ())
      isplitr
      · ipureintro
        intro t
        by_cases ht : t = 0
        · subst ht; rw [LawfulPartialMap.get?_insert_eq rfl]; simp
        · rw [LawfulPartialMap.get?_insert_ne (Ne.symm ht), LawfulPartialMap.get?_empty]
          constructor
          · intro h; cases h
          · intro h; omega
      · iexact HtidA
    iexists ∅, ∅, ∅, ∅
    isplitr
    · ipureintro
      intro l
      rw [LawfulPartialMap.get?_empty, readCount_empty]
      exact ⟨rfl, rfl, rfl, rfl⟩
    iframe Hgh HrA HwA HexpA
    isplitr
    · iapply BigSepM.bigSepM_empty.mpr; itrivial
    isplitr
    · iapply BigSepM.bigSepM_empty.mpr; itrivial
    · iapply BigSepM.bigSepM_empty.mpr; itrivial
  · isplitl [Htr]
    · unfold traceIs; iexact Htr
    isplitl [Hcb]
    · unfold noCallbacks cbListIs; iexact Hcb
    · unfold tidToken tidOwned; iexact Htid0

/-! ## 2. Iris-free safety, trace-invariant, and termination adequacy theorems -/

/-- Safety + postcondition adequacy handing the main thread's exclusive `tidToken 0`. -/
theorem pion_adequate_tid {GF : BundledGFunctors} [PionGpreS .hasLC GF]
    (e : Expr) (t0 : Trace) (ct : CodeTable) (φ : Val → Prop)
    (Hwp : ∀ [hGS : PionGS .hasLC GF], hGS.ct = ct →
      @traceIs .hasLC GF hGS t0 ∗ @noCallbacks .hasLC GF hGS ∗ @tidToken .hasLC GF hGS 0 ⊢
        iprop(WP e @ Stuckness.NotStuck ; ⊤ {{ v, ⌜φ v⌝ }})) :
    adequate .NotStuck e ⟨∅, t0, [], ct, 0⟩ (fun v _ => φ v) := by
  refine wp_adequacy (GF := GF) .NotStuck e ⟨∅, t0, [], ct, 0⟩ φ ?_
  intro hInv κs
  imod pion_init_empty (GF := GF) hInv t0 ct
    with ⟨%γh, %γr, %γw, %γe, %γt, %γcb, %γtid, Hinterp, Htr, Hcb, Htid0⟩
  let hGS := mkPionGS (GF := GF) hInv γh γr γw γe γt γcb γtid ct
  imodintro
  iexists (fun σ' _ => @stateInterp _ _ _ (@instPionStateInterp .hasLC GF hGS) σ' 0 [] 0),
          (fun _ => iprop(True))
  isplitl [Hinterp]
  · iexact Hinterp
  · iapply Hwp rfl $$ [$Htr $Hcb $Htid0]

/-- Standard safety + postcondition adequacy for any `[PionGpreS .hasLC GF]`. -/
theorem pion_adequate {GF : BundledGFunctors} [PionGpreS .hasLC GF]
    (e : Expr) (t0 : Trace) (ct : CodeTable) (φ : Val → Prop)
    (Hwp : ∀ [hGS : PionGS .hasLC GF], hGS.ct = ct →
      @traceIs .hasLC GF hGS t0 ∗ @noCallbacks .hasLC GF hGS ⊢
        iprop(WP e @ Stuckness.NotStuck ; ⊤ {{ v, ⌜φ v⌝ }})) :
    adequate .NotStuck e ⟨∅, t0, [], ct, 0⟩ (fun v _ => φ v) :=
  pion_adequate_tid (GF := GF) e t0 ct φ fun hct => by
    iintro ⟨Htr, Hcb, _⟩
    iapply Hwp hct $$ [$Htr $Hcb]

/-- Every-step trace-invariant adequacy handing the main thread's exclusive `tidToken 0`. -/
theorem pion_trace_invariant_adequacy_tid {GF : BundledGFunctors} [PionGpreS .hasLC GF]
    (e : Expr) (t0 : Trace) (ct : CodeTable) (P : Trace → Prop)
    (Hwp : ∀ [hGS : PionGS .hasLC GF], hGS.ct = ct →
      @traceIs .hasLC GF hGS t0 ∗ @noCallbacks .hasLC GF hGS ∗ @tidToken .hasLC GF hGS 0 ⊢
        |={⊤}=> ∃ (N : Namespace) (R : Trace → IProp GF),
          inv N (iprop(∃ t : Trace, @traceIs .hasLC GF hGS t ∗ ⌜P t⌝ ∗ R t)) ∗
          iprop(WP e @ Stuckness.NotStuck ; ⊤ {{ _v, True }}))
    {t2 : List Expr} {σ₂ : PionState}
    (hsteps : ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* (t2, σ₂)) :
    (∀ e2 ∈ t2, PrimStep.NotStuck (e2, σ₂)) ∧ P σ₂.trace := by
  obtain ⟨n, κs, hnsteps⟩ := (Language.erasedStep_nSteps _ _).mp hsteps
  have hκnil : κs = [] := by
    cases κs with
    | nil => rfl
    | cons x _ => exact Empty.elim x
  subst hκnil
  refine wp_strong_adequacy_gen (GF := GF) (hlc := .hasLC) .NotStuck
    [e] ⟨∅, t0, [], ct, 0⟩ n [] t2 σ₂ _ (fun _ => 0) ?_ hnsteps
  intro hInv
  imod pion_init_empty (GF := GF) hInv t0 ct
    with ⟨%γh, %γr, %γw, %γe, %γt, %γcb, %γtid, Hinterp, Htr, Hcb, Htid0⟩
  let hGS := mkPionGS (GF := GF) hInv γh γr γw γe γt γcb γtid ct
  imod Hwp rfl $$ [$Htr $Hcb $Htid0] with ⟨%N, %R, #Hinv, He⟩
  imodintro
  iexists (fun σ' _ _ _ => @stateInterp _ _ _ (@instPionStateInterp .hasLC GF hGS) σ' 0 [] 0),
          [fun _ => iprop(True)],
          (fun _ => iprop(True)),
          (fun _ _ _ _ => fupd_intro)
  isplitl [Hinterp]
  · iexact Hinterp
  isplitl [He]
  · iapply BigSepL2.bigSepL2_cons.mpr
    isplitl [He]
    · iexact He
    · iapply BigSepL2.bigSepL2_nil.mpr; itrivial
  · iintro %es' %t2' %ht2 %hlen %hns Hinterp' _ _
    isimp [stateInterp] at Hinterp'
    icases Hinterp' with ⟨_, HtrA, _⟩
    imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hinv with ⟨Hbody, Hclose⟩
    icases Hbody with ⟨%t, >Htr, >%hP, HR⟩
    ihave %HtrEq : ⌜σ₂.trace = t⌝ $$ [HtrA Htr]
    · unfold traceIs
      icases ghost_map_lookup $$ HtrA Htr with %hg
      rw [LawfulPartialMap.get?_insert_eq rfl] at hg
      cases hg
      ipureintro; rfl
    imod Hclose $$ [Htr HR] with _
    · iexists t
      isplitl [Htr]
      · inext; iexact Htr
      isplitr
      · inext; ipureintro; exact hP
      · iexact HR
    imod fupd_mask_subseteq Std.LawfulSet.empty_subset with _
    imodintro
    ipureintro
    exact ⟨fun e2 he2 => hns e2 rfl he2, HtrEq.symm ▸ hP⟩

/-- Every-step Iris-free trace-invariant adequacy for any `[PionGpreS .hasLC GF]`. -/
theorem pion_trace_invariant_adequacy {GF : BundledGFunctors} [PionGpreS .hasLC GF]
    (e : Expr) (t0 : Trace) (ct : CodeTable) (P : Trace → Prop)
    (Hwp : ∀ [hGS : PionGS .hasLC GF], hGS.ct = ct →
      @traceIs .hasLC GF hGS t0 ∗ @noCallbacks .hasLC GF hGS ⊢
        |={⊤}=> ∃ (N : Namespace) (R : Trace → IProp GF),
          inv N (iprop(∃ t : Trace, @traceIs .hasLC GF hGS t ∗ ⌜P t⌝ ∗ R t)) ∗
          iprop(WP e @ Stuckness.NotStuck ; ⊤ {{ _v, True }}))
    {t2 : List Expr} {σ₂ : PionState}
    (hsteps : ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* (t2, σ₂)) :
    (∀ e2 ∈ t2, PrimStep.NotStuck (e2, σ₂)) ∧ P σ₂.trace :=
  pion_trace_invariant_adequacy_tid (GF := GF) e t0 ct P (fun hct => by
    iintro ⟨Htr, Hcb, _⟩
    iapply Hwp hct $$ [$Htr $Hcb]) hsteps

/-- Convenience corollary: every terminating execution returns a value satisfying `φ`. -/
theorem pion_result_of_wp {GF : BundledGFunctors} [PionGpreS .hasLC GF]
    (e : Expr) (t0 : Trace) (ct : CodeTable) (φ : Val → Prop)
    (Hwp : ∀ [hGS : PionGS .hasLC GF], hGS.ct = ct →
      @traceIs .hasLC GF hGS t0 ∗ @noCallbacks .hasLC GF hGS ⊢
        iprop(WP e @ Stuckness.NotStuck ; ⊤ {{ v, ⌜φ v⌝ }}))
    {v : Val} {t2' : List Expr} {σ₂ : PionState}
    (hsteps : ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* (ITree.ret v :: t2', σ₂)) :
    φ v :=
  (pion_adequate (GF := GF) e t0 ct φ Hwp).adequate_result t2' σ₂ v hsteps

/-- Convenience corollary: no reachable configuration can contain a stuck thread. -/
theorem pion_not_stuck_of_wp {GF : BundledGFunctors} [PionGpreS .hasLC GF]
    (e : Expr) (t0 : Trace) (ct : CodeTable)
    (Hwp : ∀ [hGS : PionGS .hasLC GF], hGS.ct = ct →
      @traceIs .hasLC GF hGS t0 ∗ @noCallbacks .hasLC GF hGS ⊢
        iprop(WP e @ Stuckness.NotStuck ; ⊤ {{ _v, True }}))
    {t2 : List Expr} {σ₂ : PionState} {e2 : Expr}
    (hsteps : ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* (t2, σ₂)) (hmem : e2 ∈ t2) :
    PrimStep.NotStuck (e2, σ₂) :=
  (pion_adequate (GF := GF) e t0 ct (fun _ => True) Hwp).adequate_not_stuck t2 σ₂ e2 rfl hsteps hmem

/-- Total adequacy from `TWP` handing the main thread's exclusive `tidToken 0`. -/
theorem pion_total_adequate_tid {GF : BundledGFunctors} [PionGpreS .hasLC GF]
    (e : Expr) (t0 : Trace) (ct : CodeTable) (φ : Val → Prop)
    (Htwp : ∀ [hGS : PionGS .hasLC GF], hGS.ct = ct →
      @traceIs .hasLC GF hGS t0 ∗ @noCallbacks .hasLC GF hGS ∗ @tidToken .hasLC GF hGS 0 ⊢
        iprop(WP e @ Stuckness.NotStuck ; ⊤ [{ v, ⌜φ v⌝ }])) :
    Relation.StronglyNormalizing Language.ErasedStep ([e], ⟨∅, t0, [], ct, 0⟩) ∧
    (∀ t2 σ₂ e2, ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* (t2, σ₂) → e2 ∈ t2 → PrimStep.NotStuck (e2, σ₂)) ∧
    (∀ v t2' σ₂, ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* (ITree.ret v :: t2', σ₂) → φ v) := by
  have hsn : Relation.StronglyNormalizing Language.ErasedStep ([e], ⟨∅, t0, [], ct, 0⟩) := by
    refine twp_total (GF := GF) (hlc := .hasLC) .NotStuck e ⟨∅, t0, [], ct, 0⟩
      (fun _ => iprop(True)) 0 0 ?_
    intro hInv
    imod pion_init_empty (GF := GF) hInv t0 ct
      with ⟨%γh, %γr, %γw, %γe, %γt, %γcb, %γtid, Hinterp, Htr, Hcb, Htid0⟩
    let hGS := mkPionGS (GF := GF) hInv γh γr γw γe γt γcb γtid ct
    imodintro
    iexists (fun σ' _ _ _ => @stateInterp _ _ _ (@instPionStateInterp .hasLC GF hGS) σ' 0 [] 0),
            (fun _ => 0),
            (fun _ => iprop(True)),
            (fun _ _ _ _ => fupd_intro)
    isplitl [Hinterp]
    · iexact Hinterp
    iintro -
    iapply twp.wand $$ [Htr Hcb Htid0]
    · iapply Htwp rfl $$ [$Htr $Hcb $Htid0]
    iintro %_ _; itrivial
  have hadeq := pion_adequate_tid (GF := GF) e t0 ct φ fun hct => by
    iintro H
    iapply twp.to_wp
    iapply Htwp hct $$ H
  exact ⟨hsn,
    fun t2 σ₂ e2 hsteps hmem => hadeq.adequate_not_stuck t2 σ₂ e2 rfl hsteps hmem,
    fun v t2' σ₂ hsteps => hadeq.adequate_result t2' σ₂ v hsteps⟩

/-- Iris-free termination + safety + postcondition adequacy from `TWP` for any
    `[PionGpreS .hasLC GF]`. -/
theorem pion_total_adequate {GF : BundledGFunctors} [PionGpreS .hasLC GF]
    (e : Expr) (t0 : Trace) (ct : CodeTable) (φ : Val → Prop)
    (Htwp : ∀ [hGS : PionGS .hasLC GF], hGS.ct = ct →
      @traceIs .hasLC GF hGS t0 ∗ @noCallbacks .hasLC GF hGS ⊢
        iprop(WP e @ Stuckness.NotStuck ; ⊤ [{ v, ⌜φ v⌝ }])) :
    Relation.StronglyNormalizing Language.ErasedStep ([e], ⟨∅, t0, [], ct, 0⟩) ∧
    (∀ t2 σ₂ e2, ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* (t2, σ₂) → e2 ∈ t2 → PrimStep.NotStuck (e2, σ₂)) ∧
    (∀ v t2' σ₂, ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* (ITree.ret v :: t2', σ₂) → φ v) :=
  pion_total_adequate_tid (GF := GF) e t0 ct φ fun hct => by
    iintro ⟨Htr, Hcb, _⟩
    iapply Htwp hct $$ [$Htr $Hcb]

/-- Direct termination corollary: from `TWP`, execution always reaches a terminal
    value configuration in finitely many steps whose return value satisfies `φ`. -/
theorem pion_terminates_with_result {GF : BundledGFunctors} [PionGpreS .hasLC GF]
    (e : Expr) (t0 : Trace) (ct : CodeTable) (φ : Val → Prop)
    (Htwp : ∀ [hGS : PionGS .hasLC GF], hGS.ct = ct →
      @traceIs .hasLC GF hGS t0 ∗ @noCallbacks .hasLC GF hGS ⊢
        iprop(WP e @ Stuckness.NotStuck ; ⊤ [{ v, ⌜φ v⌝ }])) :
    ∃ (v : Val) (t2' : List Expr) (σ₂ : PionState),
      ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* (ITree.ret v :: t2', σ₂) ∧
      (∀ e' ∈ t2', ∃ v', toVal e' = some v') ∧
      φ v := by
  obtain ⟨hsn, hns, hres⟩ := pion_total_adequate (GF := GF) e t0 ct φ Htwp
  have hex : ∀ ρ, Relation.StronglyNormalizing Language.ErasedStep ρ →
      ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* ρ →
      ∃ ρ_fin, ([e], ⟨∅, t0, [], ct, 0⟩) -·->ₜₚ* ρ_fin ∧
        ∀ ρ', ¬ (ρ_fin -·->ₜₚ ρ') := by
    intro ρ hacc
    induction hacc with
    | intro x _ ih =>
      intro hreach
      by_cases hstep : ∃ y, x -·->ₜₚ y
      · rcases hstep with ⟨y, hxy⟩
        exact ih y hxy (hreach.tail hxy)
      · exact ⟨x, hreach, fun y hy => hstep ⟨y, hy⟩⟩
  obtain ⟨⟨t_fin, σ_fin⟩, hreach, hirr⟩ := hex _ hsn FromMathlib.Relation.ReflTransGen.refl
  have hall_val : ∀ e' ∈ t_fin, ∃ v', toVal e' = some v' := by
    intro e' he'
    rcases hns t_fin σ_fin e' hreach he' with hsome | ⟨obs, e'', σ'', efs, hprim⟩
    · exact Option.isSome_iff_exists.mp hsome
    · exfalso
      obtain ⟨p, q, rfl⟩ := List.append_of_mem he'
      exact hirr (p ++ e'' :: q ++ efs, σ'') ⟨obs, Language.Step.atomic hprim p q⟩
  have hnonempty : t_fin ≠ [] := by
    have hge : ∀ (ρ₁ ρ₂ : List Expr × PionState), ρ₁ -·->ₜₚ* ρ₂ → ρ₁.1.length ≤ ρ₂.1.length := by
      intro ρ₁ ρ₂ hr
      induction hr with
      | refl => exact Nat.le_refl _
      | tail _ hstep ih =>
        rcases hstep with ⟨_, ⟨_, p, q⟩⟩
        simp only [List.length_append, List.length_cons] at ih ⊢
        omega
    have := hge _ _ hreach
    intro hnil
    rw [hnil] at this
    simp at this
  cases ht : t_fin with
  | nil => exact (hnonempty ht).elim
  | cons e0 t2' =>
    rw [ht] at hall_val hreach
    obtain ⟨v0, hv0⟩ := hall_val e0 (by simp)
    have he0 : e0 = ITree.ret v0 := (ToVal.coe_of_toVal_eq_some hv0).symm
    subst he0
    exact ⟨v0, t2', σ_fin, hreach, fun e' he' => hall_val e' (by simp [he']),
      hres v0 t2' σ_fin hreach⟩

end PionLean.Sem
