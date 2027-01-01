import PionLean.Refine.Rep
import Lean
/-!
Keeping track of the heap in a refinement proof.

The context of a proof has one `ht : Heap.To S H₀ H` from the heap at the start to the present
one, `Heap.rep H F x y` for what is known of the present heap, `Heap.From H₀ T F` for the new cells, and
`Locs.Disj` facts. `heap_step` moves all of this over a step `Heap.To S' H H'`.
-/
namespace PionLean.Sem
open Lean Elab Tactic Meta

/-- `t`, whose running out of recursion or steps is a failure like others: the message says no longer that it was the
limits, for `first` does not go on after such an error. -/
elab "guarded " t:tacticSeq : tactic => do
  let now ← IO.getNumHeartbeats
  tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000, initHeartbeats := now }) (evalTactic t)) fun e => do
    if e.isRuntime then throwError "over the limits" else throw e

/-- Closes `Locs.Disj A B`. -/
syntax "heap_disj" : tactic
/-- Closes `¬ S l`. -/
syntax "heap_notin" : tactic
/-- Closes `Heap.From H₀ T F`. -/
syntax "heap_from" : tactic

private def setGoal (n : Name) (k : Nat) : TacticM (MVarId × Array Lean.Expr) := withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity n k do throwError "not a fact of sets of cells{indentExpr t}"
  let a := t.getAppArgs
  if a.any (·.getAppFn.isMVar) then throwError "a set of cells is not known{indentExpr t}"
  return (g, a)

private def none? (e : Lean.Expr) : Bool := e.isConstOf ``Locs.none
private def or? (e : Lean.Expr) : Bool := e.isAppOfArity ``Locs.or 2
private def part? (e : Lean.Expr) : Bool := e.isAppOfArity ``Locs.Part 3
private def one? (e : Lean.Expr) : Bool := e.isAppOfArity ``Locs.one 1

/-- How `F` is one of the sets that `T` is made of: the sides to take, from inside. -/
partial def inOr (T F : Lean.Expr) : Option (List Bool) :=
  if T == F then some []
  else if T.isAppOfArity ``Locs.or 2 then
    match inOr (T.getArg! 0) F with
    | some p => some (p ++ [true])
    | none => (inOr (T.getArg! 1) F).map (· ++ [false])
  else none

/-- The side `p` (`inOr`) of a set that is apart from `B`. -/
theorem Locs.Disj.sideL {A A' B : Locs} (h : (A.or A').Disj B) : A.Disj B := fun l a b => h l (.inl a) b
theorem Locs.Disj.sideR {A A' B : Locs} (h : (A.or A').Disj B) : A'.Disj B := fun l a b => h l (.inr a) b
theorem Locs.Disj.noneL {B : Locs} : Locs.none.Disj B := fun _ h _ => h.elim
theorem Locs.Disj.noneR {A : Locs} : A.Disj .none := fun _ _ h => h.elim
theorem Locs.Disj.partOne {F : Locs} {t : Loc → Nat} {i : Nat} {a : Addr} (hi : 0 ≠ i) (h : t a.loc = 0) :
    (F.Part t i).Disj (.one a) := Locs.Part.disjOne h hi

/-- What the hypotheses say of sets of cells, looked up instead of tried one after the other. -/
structure SetFacts where
  /-- `Locs.Disj A B`. -/
  disj : Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr := {}
  /-- Those of the above where a side is a union. -/
  unions : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  /-- By `F`: `H`, `T` and the proof of `Heap.From H T F`. -/
  froms : Std.HashMap Lean.Expr (Array (Lean.Expr × Lean.Expr × Lean.Expr)) := {}
  /-- `Heap.Had H F`, by `H` and `F`. -/
  had : Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr := {}
  /-- By `a`: `S` and the proof of `S a.loc`. -/
  mems : Std.HashMap Lean.Expr (Array (Lean.Expr × Lean.Expr)) := {}
  /-- `t a.loc = 0`, by `t` and `a`. -/
  zero : Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr := {}
  /-- `¬ S a.loc`, by `S` and `a`. -/
  notin : Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr := {}
  /-- What has been found. -/
  memo : IO.Ref (Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr)
  /-- What cannot be found, or is being looked for, in the question of now. -/
  failed : IO.Ref (Std.HashSet (Lean.Expr × Lean.Expr))

private def locArg? (e : Lean.Expr) : Option Lean.Expr := if e.isAppOfArity ``Addr.loc 1 then some e.appArg! else none

def SetFacts.get : MetaM SetFacts := do
  let mut r : SetFacts := { memo := ← IO.mkRef {}, failed := ← IO.mkRef {} }
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    let p := Lean.Expr.fvar d.fvarId
    if t.isAppOfArity ``Locs.Disj 2 then
      let a := t.getArg! 0; let b := t.getArg! 1
      r := { r with disj := r.disj.insert (a, b) p }
      if or? a || or? b then r := { r with unions := r.unions.push (a, b, p) }
    else if t.isAppOfArity ``Heap.From 3 then
      let f := t.getArg! 2
      r := { r with froms := r.froms.insert f ((r.froms.getD f #[]).push (t.getArg! 0, t.getArg! 1, p)) }
    else if t.isAppOfArity ``Heap.Had 2 then r := { r with had := r.had.insert (t.getArg! 0, t.getArg! 1) p }
    else if t.isAppOfArity ``Eq 3 then
      let l := t.getArg! 1
      if l.isApp && (t.getArg! 2).nat? == some 0 then
        if let some a := locArg? l.appArg! then r := { r with zero := r.zero.insert (l.appFn!, a) p }
    else if t.isAppOfArity ``Not 1 then
      let l := t.appArg!
      if l.isApp then if let some a := locArg? l.appArg! then r := { r with notin := r.notin.insert (l.appFn!, a) p }
    else if t.isApp then
      if let some a := locArg? t.appArg! then
        unless one? t.appFn! do r := { r with mems := r.mems.insert a ((r.mems.getD a #[]).push (t.appFn!, p)) }
  return r

private def nePf (i j : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some a ← getNatValue? i | return none
  let some b ← getNatValue? j | return none
  if a == b then return none
  return some (← mkDecideProof (← mkAppM ``Ne #[i, j]))

/-- A proof of `Locs.Disj A B`. -/
partial def SetFacts.apart (s : SetFacts) (A B : Lean.Expr) (fuel : Nat := 40) : MetaM (Option Lean.Expr) := do
  if none? A then return some (← mkAppOptM ``Locs.Disj.noneL #[B])
  if none? B then return some (← mkAppOptM ``Locs.Disj.noneR #[A])
  if let some p := s.disj[(A, B)]? then return some p
  if let some p := s.disj[(B, A)]? then return some (← mkAppM ``Locs.Disj.symm #[p])
  if let some p := (← s.memo.get)[(A, B)]? then return some p
  if let some p := (← s.memo.get)[(B, A)]? then return some (← mkAppM ``Locs.Disj.symm #[p])
  if fuel == 0 || (← s.failed.get).contains (A, B) then return none
  s.failed.modify fun m => (m.insert (A, B)).insert (B, A)
  let r ← go (fuel - 1)
  if let some p := r then s.memo.modify (·.insert (A, B) p)
  return r
where
  sym (p : Lean.Expr) : MetaM Lean.Expr := mkAppM ``Locs.Disj.symm #[p]
  side (p : Lean.Expr) (path : List Bool) : MetaM Lean.Expr :=
    path.reverse.foldlM (init := p) fun p l => mkAppM (if l then ``Locs.Disj.sideL else ``Locs.Disj.sideR) #[p]
  go (fuel : Nat) : MetaM (Option Lean.Expr) := do
    if or? A then
      let some p ← s.apart (A.getArg! 0) B fuel | return none
      let some q ← s.apart (A.getArg! 1) B fuel | return none
      return some (← mkAppM ``Locs.Disj.orL #[p, q])
    if or? B then
      let some p ← s.apart A (B.getArg! 0) fuel | return none
      let some q ← s.apart A (B.getArg! 1) fuel | return none
      return some (← mkAppM ``Locs.Disj.orR #[p, q])
    for (p, q, h) in s.unions do
      if let (some i, some j) := (inOr p A, inOr q B) then return some (← sym (← side (← sym (← side h i)) j))
      if let (some i, some j) := (inOr p B, inOr q A) then return some (← side (← sym (← side h i)) j)
    if part? A && part? B && A.getArg! 0 == B.getArg! 0 && A.getArg! 1 == B.getArg! 1 then
      if let some h ← nePf (A.getArg! 2) (B.getArg! 2) then
        return some (← mkAppOptM ``Locs.Part.disj #[A.getArg! 0, A.getArg! 1, none, none, h])
    for (x, c, f) in [(A, B, false), (B, A, true)] do
      if part? x && one? c then
        if let some h := s.zero[(x.getArg! 1, c.appArg!)]? then
          if let some n ← nePf (mkNatLit 0) (x.getArg! 2) then
            let p ← mkAppOptM ``Locs.Disj.partOne #[x.getArg! 0, x.getArg! 1, x.getArg! 2, c.appArg!, n, h]
            return some (← if f then sym p else pure p)
    if part? A then
      if let some p ← s.apart (A.getArg! 0) B fuel then return some (← mkAppOptM ``Locs.Disj.partL #[none, none, A.getArg! 1, A.getArg! 2, p])
    if part? B then
      if let some p ← s.apart A (B.getArg! 0) fuel then return some (← mkAppOptM ``Locs.Disj.partR #[none, none, B.getArg! 1, B.getArg! 2, p])
    for (x, c, f) in [(A, B, false), (B, A, true)] do
      if one? x then
        for (G, h) in s.mems.getD x.appArg! #[] do
          if let some p ← s.apart G c fuel then
            let p ← mkAppM ``Locs.Disj.mem #[p, h]
            return some (← if f then sym p else pure p)
    -- one was there at the start, the other is new since or part of what may be shared
    for (x, c, f) in [(A, B, false), (B, A, true)] do
      for (H, T, h) in s.froms.getD x #[] do
        let some k := s.had[(H, c)]? | continue
        if let some p ← s.apart T c fuel then
          let p ← mkAppM ``Heap.Had.disj #[k, h, p]
          return some (← if f then sym p else pure p)
    return none

/-- `apart` as a question of its own. -/
def SetFacts.disj? (s : SetFacts) (A B : Lean.Expr) : MetaM (Option Lean.Expr) := do s.failed.set {}; s.apart A B

/-- A proof of `¬ S a.loc`. -/
def SetFacts.notin? (s : SetFacts) (S a : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if let some p := s.notin[(S, a)]? then return some p
  let some p ← s.disj? S (mkApp (mkConst ``Locs.one) a) | return none
  return some (← mkAppM ``Locs.Disj.notin #[p])

/-- A proof of `Heap.From H T F`. `T` is not split: what `F` is part of or comes from is one of the sets of `T` in the end. -/
partial def SetFacts.from? (s : SetFacts) (H T F : Lean.Expr) (fuel : Nat := 40) : MetaM (Option Lean.Expr) := do
  if none? F then return some (← mkAppOptM ``Heap.From.none #[H, T])
  if let some p := inOr T F then
    let rec inj (T : Lean.Expr) : List Bool → MetaM Lean.Expr
      | [] => mkAppOptM ``Heap.From.self #[H, F]
      | l :: r => do
        let q ← inj (T.getArg! (if l then 0 else 1)) r
        mkAppOptM (if l then ``Heap.From.toL else ``Heap.From.toR) #[H, T.getArg! 0, T.getArg! 1, F, q]
    return some (← inj T p.reverse)
  let hs := s.froms.getD F #[]
  for (H', T', p) in hs do if H' == H && T' == T then return some p
  for (H', T', p) in hs do if H' == H && none? T' then return some (← mkAppOptM ``Heap.From.new #[H, T, F, p])
  if fuel == 0 then return none
  if or? F then
    let some p ← s.from? H T (F.getArg! 0) (fuel - 1) | return none
    let some q ← s.from? H T (F.getArg! 1) (fuel - 1) | return none
    return some (← mkAppM ``Heap.From.or #[p, q])
  if part? F then
    if let some p ← s.from? H T (F.getArg! 0) (fuel - 1) then return some (← mkAppOptM ``Heap.From.part #[none, none, none, F.getArg! 1, F.getArg! 2, p])
  for (H', G, h) in hs do
    if H' == H && G != F then
      if let some p ← s.from? H T G (fuel - 1) then return some (← mkAppM ``Heap.From.trans #[p, h])
  if one? F then
    for (G, h) in s.mems.getD F.appArg! #[] do
      if let some p ← s.from? H T G (fuel - 1) then return some (← mkAppM ``Heap.From.trans #[p, ← mkAppOptM ``Heap.From.mem #[H, none, none, h]])
  return none

private def close (g : MVarId) (p : Option Lean.Expr) (what : String) : TacticM Unit := do
  let some p := p | throwError "{what}: not known{indentExpr (← g.getType)}"
  g.assign p; replaceMainGoal []

elab_rules : tactic | `(tactic| heap_disj) => do
  let (g, a) ← setGoal ``Locs.Disj 2
  g.withContext do close g (← (← SetFacts.get).disj? a[0]! a[1]!) "heap_disj"

elab_rules : tactic | `(tactic| heap_notin) => do
  let g ← getMainGoal
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let some l := t.not? | throwError "heap_notin: not known{indentExpr t}"
    let some a := (if l.isApp then locArg? l.appArg! else none) | throwError "heap_notin: not known{indentExpr t}"
    close g (← (← SetFacts.get).notin? l.appFn! a) "heap_notin"

elab_rules : tactic | `(tactic| heap_from) => do
  let (g, a) ← setGoal ``Heap.From 3
  g.withContext do close g (← (← SetFacts.get).from? a[0]! a[1]! a[2]!) "heap_from"

/-- Adds the fact that `f` applied to `xs` proves. -/
private def addPf (f : Name) (xs : Array Lean.Expr) (nm : Name) : TacticM Bool := do
  let g ← getMainGoal
  let g ← g.withContext do
    let some v ← (try pure (some (← instantiateMVars (← mkAppM f xs))) catch _ => pure none) | return none
    if v.hasExprMVar then return none
    let (_, g) ← (← g.assert nm (← instantiateMVars (← inferType v)) v).intro1P
    return some g
  let some g := g | return false
  replaceMainGoal [g]; return true

private def addFact (e : TSyntax `term) (nm : Name) : TacticM Bool := do
  let s ← saveState
  try
    withMainContext do
      let v ← Term.withoutErrToSorry <| elabTermEnsuringType e none
      Term.synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars v
      if v.hasExprMVar then throwError "unassigned"
      let t ← instantiateMVars (← inferType v)
      let (_, g) ← (← (← getMainGoal).assert nm t v).intro1P
      replaceMainGoal [g]
    return true
  catch _ => s.restore; return false

private def findHyps {α : Type} (p : LocalDecl → MetaM (Option α)) : TacticM (Array α) := withMainContext do
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    match ← p d with | some x => return acc.push x | none => return acc

elab "heap_step" : tactic => do
  let t0 ← IO.mkRef (← IO.monoMsNow)
  let lap (w : String) : TacticM Unit := do
    if prefine.slow.get (← getOptions) then
      let n ← IO.monoMsNow
      if n - (← t0.get) > 60 then IO.eprintln s!"      heap_step {w} {n - (← t0.get)}ms"
      t0.set n
  let (tos, fromAll, reps, cells, hass) ← withMainContext do
    let mut tos := #[]
    let mut fromAll := #[]
    let mut reps := #[]
    let mut cells := #[]
    let mut hass := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      let tc := t.consumeMData
      if tc.isAppOfArity ``Heap.From 3 then
        fromAll := fromAll.push (d.fvarId, d.userName, tc.getArg! 0, tc.getArg! 1, tc.getArg! 2)
      else if tc.isAppOfArity ``Heap.rep 7 then
        reps := reps.push (d.fvarId, d.userName, tc.getArg! 0, tc.getArg! 1)
      else if tc.isAppOfArity ``Heap.at 5 then
        cells := cells.push (d.fvarId, d.userName, tc.getArg! 0, tc.getArg! 3)
      else if tc.isAppOfArity ``Heap.Has 2 then
        hass := hass.push (d.fvarId, d.userName, tc.getArg! 0, tc.getArg! 1)
      else
        let tw ← whnfR tc
        if tw.isAppOfArity ``Heap.To 3 then
          tos := tos.push (d.fvarId, d.userName, tw.getArg! 0, tw.getArg! 1, tw.getArg! 2)
    return (tos, fromAll, reps, cells, hass)
  let some (h', _, S, H, _) := tos.back? | throwError "no step"
  let some (ht, htName, htGoal, H0, _) := tos.find? (fun (f, _, _, _, b) => b == H && f != h') | throwError "no history"
  let froms := fromAll.filter fun (_, _, Hf, _, _) => Hf == H
  let reps := reps.filter fun (_, _, Hr, _) => Hr == H
  let cells := cells.filter fun (_, _, Hc, _) => Hc == H
  let hass := hass.filter fun (_, _, Hh, _) => Hh == H
  lap "find"
  let mut old := #[h', ht]
  let facts0 ← withMainContext SetFacts.get
  let mut seen : Std.HashSet (Lean.Expr × Lean.Expr) := {}
  let mut hdHyps : Array Hypothesis := #[]
  let hasDisj (F G : Lean.Expr) : Bool :=
    facts0.disj.contains (F, G) || facts0.disj.contains (G, F) || seen.contains (F, G) || seen.contains (G, F)
  let mkHyp (nm : Name) (xs : Array Lean.Expr) (fn : Name) : TacticM (Option Hypothesis) := withMainContext do
    try
      let v ← instantiateMVars (← mkAppM fn xs)
      if v.hasExprMVar then return none
      let ty ← instantiateMVars (← inferType v)
      return some { userName := nm, type := ty, value := v }
    catch _ => return none
  for (f, _, _, T, F) in froms do
    for (r, _, _, G) in reps do
      if hasDisj F G then continue
      seen := (seen.insert (F, G)).insert (G, F)
      if let some p ← withMainContext (facts0.disj? T G) then
        if let some h ← mkHyp `hd #[.fvar f, .fvar r, p] ``Heap.From.disj then hdHyps := hdHyps.push h
    -- an object that is opened has no `rep` of its own, only its parts and cell do
    for (r, _, _, G) in hass do
      if hasDisj F G then continue
      seen := (seen.insert (F, G)).insert (G, F)
      if let some p ← withMainContext (facts0.disj? T G) then
        if let some h ← mkHyp `hd #[.fvar r, .fvar f, p] ``Heap.Had.disj then hdHyps := hdHyps.push h
    for (c, _, _, addr) in cells do
      if let some p ← withMainContext (facts0.notin? T addr) then
        if let some h ← mkHyp `hd #[.fvar f, .fvar c, p] ``Heap.From.disjAt then hdHyps := hdHyps.push h
  if !hdHyps.isEmpty then
    let (_, g') ← (← getMainGoal).assertHypotheses hdHyps
    replaceMainGoal [g']
  lap "new"
  let mut stepHyps : Array Hypothesis := #[]
  if H != H0 then
    for (f, nm, _, _, _) in froms do
      if let some h ← mkHyp nm #[.fvar ht, .fvar f] ``Heap.To.from_ then
        stepHyps := stepHyps.push h; old := old.push f
  lap "froms"
  for (r, nm, _, _) in hass do
    if let some h ← mkHyp nm #[.fvar h', .fvar r] ``Heap.To.has then
      stepHyps := stepHyps.push h; old := old.push r
  lap "has"
  let facts ← withMainContext SetFacts.get
  for (r, nm, _, G) in reps do
    if let some p ← withMainContext (facts.disj? G S) then
      if let some h ← mkHyp nm #[.fvar h', .fvar r, p] ``Heap.To.rep then
        stepHyps := stepHyps.push h; old := old.push r
  lap "reps"
  for (c, nm, _, addr) in cells do
    if let some p ← withMainContext (facts.notin? S addr) then
      if let some h ← mkHyp nm #[.fvar h', .fvar c, p] ``Heap.To.at_ then
        stepHyps := stepHyps.push h; old := old.push c
  lap "cells"
  let some pFrom ← withMainContext (facts.from? H0 htGoal S)
    | throwError "heap_step: the step writes to cells outside the set of the goal"
  let some toHyp ← mkHyp htName #[.fvar ht, .fvar h', pFrom] ``Heap.To.step
    | throwError "heap_step: the step writes to cells outside the set of the goal"
  stepHyps := stepHyps.push toHyp
  let (_, g) ← (← getMainGoal).assertHypotheses stepHyps
  let g ← g.tryClearMany old
  replaceMainGoal [g]
  lap "to"

/-- Steps over a call whose result has no heap part, by its refinement theorem. -/
macro "rcall " t:term : tactic => `(tactic| (refine Refines.callP $t fun _ _ _ hs => ?_; heap_step))

/-- Both sides return. -/
macro "rret" : tactic => `(tactic| exact Refines.ret (Ok.plain (by assumption) (by first | rfl | simp)))

end PionLean.Sem
