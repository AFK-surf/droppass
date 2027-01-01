import PionLean.Refine
/-!
Arrays of arrays whose elements are changed in place (`xs[i][j] = v`). The program writes to the cell of the element, so
each element needs cells of its own: `Rep` of these arrays says so, by a numbering of the cells.
-/
open Iris.Std
open Aeneas.Std (Result)

namespace PionLean.Sem

/-- The array at `a` holds the elements of `xs`, each in cells of its own. -/
def NestRel {α β : Type} [Codec β] [Rep α β] (H : Heap) (F : Locs) (xs : Pion.Array (Pion.Array α)) (a : Addr) : Prop :=
  F a.loc ∧ ∃ (ys : List Addr) (t : Loc → Nat), H.at (List Addr) a ys ∧ xs.val.length = ys.length ∧ ys.length ≤ Rt.maxLen ∧
    ∀ (i : Nat) (x : Pion.Array α) (y : Addr), xs.val[i]? = some x → ys[i]? = some y →
      Rep.rel H (fun l => (F l ∧ l ≠ a.loc) ∧ t l = i) x y

instance (priority := high) {α β : Type} [Codec β] [Rep α β] : Rep (Pion.Array (Pion.Array α)) Addr where
  rel := NestRel
  mono h := by
    rintro ⟨h0, ys, t, h1, h2, h3, h4⟩
    exact ⟨h _ h0, ys, t, h1, h2, h3, fun i x y ex ey => Rep.mono (fun l hl => ⟨⟨h l hl.1.1, hl.1.2⟩, hl.2⟩) (h4 i x y ex ey)⟩
  frame h := by
    rintro ⟨h0, ys, t, h1, h2, h3, h4⟩
    exact ⟨h0, ys, t, (h _ h0).trans h1, h2, h3, fun i x y ex ey => Rep.frame (fun l hl => h l hl.1.1) (h4 i x y ex ey)⟩

theorem get_val {α : Type} {xs : Pion.Array α} {i : Aeneas.Std.I32} {x : α} (h : Pion.Array.get xs i = .ok x) :
    (0 ≤ i.val ∧ i.val < xs.val.length) ∧ xs.val[i.val.toNat]? = some x := by
  unfold Pion.Array.get Pion.listGet at h
  split at h
  next hi =>
    simp only [Pion.inBounds] at hi
    refine ⟨hi, ?_⟩
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [Aeneas.Std.Result.ok.injEq] at h
    exact congrArg some h
  · exact absurd h (by simp)
theorem set_val {α : Type} {xs : Pion.Array α} {i : Aeneas.Std.I32} (x : α) (hi : 0 ≤ i.val ∧ i.val < xs.val.length) :
    Pion.Array.set xs i x = .ok ⟨xs.val.set i.val.toNat x⟩ := by
  unfold Pion.Array.set Pion.listSet
  rw [if_pos (by simp only [Pion.inBounds]; exact hi)]; simp only [rbind_ok]

variable {α β : Type} [Codec β] [Rep α β] {H : Heap} {F G : Locs} {a : Addr}

theorem nest_nil (h : H.at (List Addr) a []) : H.rep (.one a) (Pion.Array.ofList [] : Pion.Array (Pion.Array α)) a :=
  ⟨⟨rfl, [], fun _ => 0, h, rfl, Nat.zero_le _, fun i x y ex => by simp [Pion.Array.ofList] at ex⟩, by
    rintro l rfl; unfold Heap.at at h; rw [h]; exact Option.some_ne_none _⟩

/-- With the element at `k` in the cells `G`, which are new to the array. -/
theorem nest_put {xs xs' : Pion.Array (Pion.Array α)} {ys ys' : List Addr} {k : Nat} {t : Loc → Nat} {x : Pion.Array α} {y : Addr}
    (h0 : F a.loc) (hF : H.Has F) (hy : H.rep G x y) (hd : G.Disj F) (h2 : xs'.val.length = ys'.length) (h3 : ys'.length ≤ Rt.maxLen)
    (h4 : ∀ (i : Nat) (x : Pion.Array α) (y : Addr), xs.val[i]? = some x → ys[i]? = some y →
      Rep.rel H (fun l => (F l ∧ l ≠ a.loc) ∧ t l = i) x y)
    (ex : ∀ i, xs'.val[i]? = if i = k then some x else xs.val[i]?) (ey : ∀ i, ys'[i]? = if i = k then some y else ys[i]?) :
    (H.put a ys').rep (F.or G) xs' a := by
  refine ⟨⟨.inl h0, ys', F.retag t k, Heap.at_put_same, h2, h3, fun i u v eu ev => ?_⟩, ?_⟩
  · have fr : ∀ (A : Locs), (∀ l, A l → l ≠ a.loc) → ∀ {u : Pion.Array α} {v : Addr}, Rep.rel H A u v → Rep.rel (H.put a ys') A u v :=
      fun A hA => Rep.frame fun l hl => LawfulPartialMap.get?_insert_ne (hA l hl).symm
    refine fr _ (fun l hl => hl.1.2) ?_
    rw [ex] at eu; rw [ey] at ev
    by_cases hi : i = k
    · rw [if_pos hi] at eu ev; cases eu; cases ev
      refine Rep.mono (fun l hl => ⟨⟨.inr hl, fun e => hd l hl (e ▸ h0)⟩, ?_⟩) hy.rel
      unfold Locs.retag; rw [if_neg (hd l hl)]; exact hi.symm
    · rw [if_neg hi] at eu ev
      refine Rep.mono (fun l hl => ⟨⟨.inl hl.1.1, hl.1.2⟩, ?_⟩) (h4 i u v eu ev)
      unfold Locs.retag; rw [if_pos hl.1.1]; exact hl.2
  · rintro l (hl | hl)
    · exact Heap.put_to.dom l (hF l hl)
    · exact Heap.put_to.dom l (hy.dom l hl)

namespace Refines
variable {Γ : Ctx} {α' β' γ : Type} [Codec β'] [Codec γ] {y : Addr} {xs : Pion.Array (Pion.Array α)} {i : Aeneas.Std.I32}

theorem lenN {f : Aeneas.Std.I32 → Result α'} {g : Aeneas.Std.I32 → PionM β'} {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a)
    (h : ∀ n, Pion.Array.length xs = .ok n → Refines Γ H (f n) (g n) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.length xs) f) (Rt.Array.length Addr a >>= g) Q := by
  obtain ⟨_, ys, _, h1, h2, h3, _⟩ := hx.rel
  exact length (R := fun _ _ => True) ⟨ys, h1, List.forall₂_iff_get.mpr ⟨h2, fun _ _ _ => trivial⟩, h3⟩ h

/-- The program takes an element out; the model may do so later. -/
theorem getN {r : Result α'} {g : Addr → PionM β'} {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a)
    (h : ∀ x y ys, Pion.Array.get xs i = .ok x → H.rep F x y → F y.loc → H.at (List Addr) a ys → ys[i.val.toNat]? = some y →
      Refines Γ H r (g y) Q) : Refines Γ H r (Rt.Array.get Addr a i >>= g) Q := by
  obtain ⟨h0, ys, t, h1, h2, h3, h4⟩ := hx.rel
  unfold Rt.Array.get
  rw [pionM_bind_assoc]
  refine load h1 ?_
  unfold Rt.nth Rt.index
  by_cases hi : 0 ≤ i.val ∧ i.val < ys.length
  · have hk : i.val.toNat < ys.length := by omega
    have hk' : i.val.toNat < xs.val.length := by omega
    have he : Pion.Array.get xs i = .ok xs.val[i.val.toNat] := by
      unfold Pion.Array.get Pion.listGet
      rw [dif_pos (by simp only [Pion.inBounds]; rw [h2]; exact hi)]; rfl
    have hr := h4 _ _ _ (List.getElem?_eq_getElem hk') (List.getElem?_eq_getElem hk)
    simp only [if_pos hi, pionM_pure_bind, List.getElem?_eq_getElem hk]
    exact h _ _ ys he ⟨Rep.mono (fun _ hl => hl.1.1) hr, hx.dom⟩ hr.1.1.1 h1 (List.getElem?_eq_getElem hk)
  · simp only [if_neg hi, Rt.oob, panic_bind]
    exact panic

/-- The program takes the same element out again. -/
theorem regetN {x : Pion.Array α} {ys : List Addr} {r : Result α'} {g : Addr → PionM β'} {Q : α' → β' → Heap → Prop}
    (hg : Pion.Array.get xs i = .ok x) (hc : H.at (List Addr) a ys) (hy : ys[i.val.toNat]? = some y) (h : Refines Γ H r (g y) Q) :
    Refines Γ H r (Rt.Array.get Addr a i >>= g) Q := by
  have hi : 0 ≤ i.val ∧ i.val < ys.length := by
    have h1 := (get_val hg).1.1
    have h2 := (List.getElem?_eq_some_iff.mp hy).1
    omega
  unfold Rt.Array.get
  rw [pionM_bind_assoc]
  refine load hc ?_
  unfold Rt.nth Rt.index
  simp only [if_pos hi, pionM_pure_bind, hy]
  exact h

/-- The model takes an element out that is known. -/
theorem gotN {x : Pion.Array α} {f : Pion.Array α → Result α'} {m : PionM β'} {Q : α' → β' → Heap → Prop}
    (hg : Pion.Array.get xs i = .ok x) (h : Refines Γ H (f x) m Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.get xs i) f) m Q := by rw [hg, rbind_ok]; exact h

/-- The model is where it changes an element in place. -/
theorem atSetIn {j : Aeneas.Std.I32} {v : α} {f : Pion.Array (Pion.Array α) → Result α'} {m : PionM β'} {Q : α' → β' → Heap → Prop}
    (h : Refines Γ H (Aeneas.Std.bind (Pion.Array.get xs i) fun x => Aeneas.Std.bind (Pion.Array.set x j v) fun x' =>
      Aeneas.Std.bind (Pion.Array.set xs i x') f) m Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.get xs i) fun x => Aeneas.Std.bind (Pion.Array.set x j v) fun x' =>
      Aeneas.Std.bind (Pion.Array.set xs i x') f) m Q := h

theorem setN {x : Pion.Array α} {f : Pion.Array (Pion.Array α) → Result α'} {g : Unit → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a) (hy : H.rep G x y) (hd : G.Disj F)
    (h : ∀ xs' H', Pion.Array.set xs i x = .ok xs' → Heap.To (.one a) H H' → H'.rep (F.or G) xs' a → Refines Γ H' (f xs') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.set xs i x) f) (Rt.Array.set Addr a i y >>= g) Q := by
  obtain ⟨h0, ys, t, h1, h2, h3, h4⟩ := hx.rel
  unfold Rt.Array.set
  simp only [pionM_bind_assoc]
  refine load h1 ?_
  unfold Rt.index
  by_cases hi : 0 ≤ i.val ∧ i.val < ys.length
  · have he := set_val x (h2 ▸ hi)
    simp only [he, if_pos hi, pionM_pure_bind, rbind_ok]
    refine store h1 (h _ _ he Heap.put_to (nest_put (k := i.val.toNat) h0 hx.dom hy hd (by simpa using h2) (by simpa using h3) h4 (fun j => ?_) (fun j => ?_)))
    · have : i.val.toNat < xs.val.length := by omega
      simp only [List.getElem?_set]; by_cases hj : i.val.toNat = j
      · subst hj; simp [this]
      · simp [hj, Ne.symm hj]
    · have : i.val.toNat < ys.length := by omega
      simp only [List.getElem?_set]; by_cases hj : i.val.toNat = j
      · subst hj; simp [this]
      · simp [hj, Ne.symm hj]
  · simp only [if_neg hi, Rt.oob, panic_bind]
    exact panic

theorem pushN {r : Result α'} {x : Pion.Array α} {g : Unit → PionM β'} {Q : α' → β' → Heap → Prop}
    (hx : H.rep F xs a) (hy : H.rep G x y) (hd : G.Disj F)
    (h : ∀ H', Heap.To (.one a) H H' → H'.rep (F.or G) (Pion.Array.push xs x) a → Refines Γ H' r (g ()) Q) :
    Refines Γ H r (Rt.Array.push Addr a y >>= g) Q := by
  obtain ⟨h0, ys, t, h1, h2, h3, h4⟩ := hx.rel
  unfold Rt.Array.push
  simp only [pionM_bind_assoc]
  refine load h1 ?_
  unfold Rt.fits
  split
  next hf =>
    rw [pionM_pure_bind]
    refine store h1 (h _ Heap.put_to (nest_put (k := ys.length) h0 hx.dom hy hd (by simp [h2]) hf h4 (fun j => ?_) (fun j => ?_)))
    · simp only [Pion.Array.push, ← h2, List.getElem?_append]
      split
      · rw [if_neg (by omega)]
      · by_cases hj : j = xs.val.length
        · simp [hj]
        · rw [if_neg hj, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · simp only [List.getElem?_append]
      split
      · rw [if_neg (by omega)]
      · by_cases hj : j = ys.length
        · simp [hj]
        · rw [if_neg hj, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · rw [panic_bind]; exact panic

/-- `xs[i][j] = v`: the program has the element already, the model takes it out, changes it and puts it back. -/
theorem setIn {j : Aeneas.Std.I32} {v : α} {w : β} {ys : List Addr} {x : Pion.Array α} {f : Pion.Array (Pion.Array α) → Result α'} {g : Unit → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a) (hg : Pion.Array.get xs i = .ok x) (hc : H.at (List Addr) a ys)
    (hy : ys[i.val.toNat]? = some y) (hv : H.rep G v w) (hd : G.Disj F)
    (h : ∀ x' xs' H', Pion.Array.set x j v = .ok x' → Pion.Array.set xs i x' = .ok xs' → Heap.To (.one y) H H' → H'.rep (F.or G) xs' a →
      Refines Γ H' (f xs') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.get xs i) fun x => Aeneas.Std.bind (Pion.Array.set x j v) fun x' =>
      Aeneas.Std.bind (Pion.Array.set xs i x') f) (Rt.Array.set β y j w >>= g) Q := by
  obtain ⟨h0, ys', t, h1, h2, h3, h4⟩ := hx.rel
  obtain rfl := Heap.at_inj hc h1
  obtain ⟨hi, ex⟩ := get_val hg
  have hr : H.rep (fun l => (F l ∧ l ≠ a.loc) ∧ t l = i.val.toNat) x y := ⟨h4 _ _ _ ex hy, fun l hl => hx.dom l hl.1.1⟩
  have hya := hr.rel.1
  rw [hg, rbind_ok]
  refine set_ hr hv (fun e => hd _ e hya.1.1) fun x' H' e1 e2 e3 => ?_
  have e4 := set_val x' hi
  rw [e4, rbind_ok]
  refine h x' _ H' e1 e4 e2 ⟨⟨.inl h0, ys, F.retag t i.val.toNat, e2.at_ hc (fun e => hya.1.2 e.symm), by simpa using h2, h3, fun k u z eu ez => ?_⟩, ?_⟩
  · simp only [List.getElem?_set] at eu
    by_cases hk : i.val.toNat = k
    · subst hk
      have hl : i.val.toNat < xs.val.length := by omega
      simp only [if_true, hl] at eu
      cases eu; cases hy.symm.trans ez
      refine Rep.mono (fun l hl => ?_) e3.rel
      rcases hl with hl | hl
      · exact ⟨⟨.inl hl.1.1, hl.1.2⟩, by unfold Locs.retag; rw [if_pos hl.1.1]; exact hl.2⟩
      · exact ⟨⟨.inr hl, fun e => hd l hl (e ▸ h0)⟩, by unfold Locs.retag; rw [if_neg (hd l hl)]⟩
    · rw [if_neg hk] at eu
      refine Rep.mono (fun l hl => ⟨⟨.inl hl.1.1, hl.1.2⟩, by unfold Locs.retag; rw [if_pos hl.1.1]; exact hl.2⟩)
        (Rep.frame (fun l hl => e2.upd l (fun e => hk ?_) (hx.dom l hl.1.1)) (h4 k u z eu ez))
      cases e; exact hya.2.symm.trans hl.2
  · rintro l (hl | hl)
    · exact e2.dom l (hx.dom l hl)
    · exact e2.dom l (hv.dom l hl)

/-- The same where what is put in has no cells. -/
theorem setInP {β : Type} [Codec β] [Plain β] {xs : Pion.Array (Pion.Array β)} {j : Aeneas.Std.I32} {v : β} {ys : List Addr} {x : Pion.Array β}
    {f : Pion.Array (Pion.Array β) → Result α'} {g : Unit → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a) (hg : Pion.Array.get xs i = .ok x) (hc : H.at (List Addr) a ys)
    (hy : ys[i.val.toNat]? = some y)
    (h : ∀ x' xs' H', Pion.Array.set x j v = .ok x' → Pion.Array.set xs i x' = .ok xs' → Heap.To (.one y) H H' → H'.rep F xs' a →
      Refines Γ H' (f xs') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.get xs i) fun x => Aeneas.Std.bind (Pion.Array.set x j v) fun x' =>
      Aeneas.Std.bind (Pion.Array.set xs i x') f) (Rt.Array.set β y j v >>= g) Q :=
  setIn hx hg hc hy (G := .none) (v := v) ⟨rfl, fun _ h => h.elim⟩ (fun _ h _ => h) fun x' xs' H' e1 e2 e3 e4 =>
    h x' xs' H' e1 e2 e3 (by have e : F.or .none = F := by { funext l; simp [Locs.or, Locs.none] }
                             exact e ▸ e4)
end Refines

/-- What a program or a model does first. -/
private partial def firstStep (e : Lean.Expr) : Lean.Expr :=
  match e.consumeMData.headBeta with
  | .letE _ _ v b _ => firstStep (b.instantiate1 v)
  | e =>
    if e.isAppOfArity ``Bind.bind 6 then firstStep (e.getArg! 4)
    else if e.isAppOfArity ``Aeneas.Std.bind 4 then firstStep (e.getArg! 2) else e

open Lean Meta Elab Tactic in
/-- Goes on only where a rule above can apply. Without this the unifier may compute with the numbers of another step. -/
elab "nest_at" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Refines 8 do throwError "nest_at"
  let r := firstStep (t.getArg! 5); let m := firstStep (t.getArg! 6)
  let addrs ← if m.getAppNumArgs > 0 then pure ((← whnfR (m.getArg! 0)).isConstOf ``Addr) else pure false
  let rows ← if r.isAppOf ``Pion.Array.get && r.getAppNumArgs > 0 then pure ((← whnfR (r.getArg! 0)).isAppOf ``Pion.Array) else pure false
  let ok := rows || match m.getAppFn.constName? with
    | some ``Rt.Array.get | some ``Rt.Array.push => addrs
    | some ``Rt.Array.set => addrs && r.isAppOf ``Pion.Array.set
    | some ``Rt.Array.length => addrs && r.isAppOf ``Pion.Array.length
    | _ => false
  unless ok do throwError "nest_at"

open Lean Meta Elab Tactic in
/-- The same for the empty array. -/
elab "nest_rep" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  -- a type that is not known yet may be one
  let array? (α : Lean.Expr) := α.getAppFn.isMVar || α.isAppOf ``Pion.Array
  let ok ← if t.isAppOfArity ``Heap.rep 7 then do
      let α ← whnfR (t.getArg! 2)
      if α.isAppOfArity ``Pion.Array 1 then pure <| array? (← whnfR α.appArg!) else pure (array? α)
    else pure false
  unless ok do throwError "nest_rep"

macro_rules | `(tactic| prep) => `(tactic| (nest_rep; exact nest_nil (by assumption)))
macro_rules | `(tactic| pstep) => `(tactic| (nest_at; first
  | (refine Refines.setInP (by assumption) (by assumption) (by assumption) (by assumption) ?_; pintros; heap_step)
  | (refine Refines.setIn (by assumption) (by assumption) (by assumption) (by assumption) (by prep) (by heap_disj) ?_; pintros; heap_step)
  | (refine Refines.setN (by assumption) (by prep) (by heap_disj) ?_; pintros; heap_step)
  | (refine Refines.pushN (by first | assumption | exact nest_nil (by assumption)) (by prep) (by heap_disj) ?_; pintros; heap_step)
  | (refine Refines.lenN (by assumption) ?_; pintros)
  | (refine Refines.regetN (by assumption) (by assumption) (by assumption) ?_)
  | (refine Refines.getN (by assumption) ?_; pintros)
  | ((fail_if_success (refine Refines.atSetIn ?_)); refine Refines.gotN (by assumption) ?_)))
end PionLean.Sem
