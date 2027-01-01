import PionLean.Refine.Bytes
import PionLean
/-!
`prefine` proves that an extracted function refines its model by walking through both of them.

It steps over reads, writes, calls (by the theorem `f.ref` of the function `f`) and both sides of a
branch, and finds the invariant of a loop: the variables of the two loops are equal or related as
before the loop. What it cannot do is left as goals.
-/
namespace PionLean.Sem
open Lean Elab Tactic Meta
open Aeneas.Std (Result ControlFlow)

private def collectExprMVars (e : Lean.Expr) (acc : Array MVarId) : Array MVarId :=
  if !e.hasExprMVar then acc
  else match e with
  | .mvar id => if acc.contains id then acc else acc.push id
  | .app f a => collectExprMVars a (collectExprMVars f acc)
  | .lam _ d b _ | .forallE _ d b _ => collectExprMVars b (collectExprMVars d acc)
  | .letE _ t v b _ => collectExprMVars b (collectExprMVars v (collectExprMVars t acc))
  | .mdata _ e' | .proj _ _ e' => collectExprMVars e' acc
  | _ => acc

private structure PfinCtx where
  sfRef : IO.Ref (Option SetFacts)
  lctxSize : Nat
  lctxDecls : Array (FVarId × Lean.Expr × Option Lean.Expr)
  unassignedMVars : Array MVarId
  hasLevelMVar : Bool
  exactMap : Std.HashMap Lean.Expr FVarId
  repsByHY : Std.HashMap (Lean.Expr × Lean.Expr) (Array LocalDecl)
  atsByHA : Std.HashMap (Lean.Expr × Lean.Expr) (Array LocalDecl)

private def PfinCtx.getSF (ctx : PfinCtx) : MetaM SetFacts := do
  if let some sf ← ctx.sfRef.get then return sf
  let sf ← SetFacts.get
  ctx.sfRef.set (some sf)
  return sf

private def localDeclValue? : LocalDecl → Option Lean.Expr
  | .ldecl _ _ _ _ v _ _ => some v
  | .cdecl .. => none

private def buildPfinCtx : MetaM PfinCtx := do
  let sfRef ← IO.mkRef none
  let lctx ← getLCtx
  let mut lctxDecls : Array (FVarId × Lean.Expr × Option Lean.Expr) := #[]
  let mut unassignedMVars : Array MVarId := #[]
  let mut hasLevelMVar := false
  let mut exactMap : Std.HashMap Lean.Expr FVarId := {}
  let mut repsByHY : Std.HashMap (Lean.Expr × Lean.Expr) (Array LocalDecl) := {}
  let mut atsByHA : Std.HashMap (Lean.Expr × Lean.Expr) (Array LocalDecl) := {}
  for d in lctx do
    if d.isImplementationDetail then continue
    let rawVal := localDeclValue? d
    lctxDecls := lctxDecls.push (d.fvarId, d.type, rawVal)
    let t := (← instantiateMVars d.type).consumeMData
    if t.hasLevelMVar then hasLevelMVar := true
    if t.hasExprMVar then unassignedMVars := collectExprMVars t unassignedMVars
    if let some rv := rawVal then
      if rv.hasMVar then
        let v ← instantiateMVars rv
        if v.hasLevelMVar then hasLevelMVar := true
        if v.hasExprMVar then unassignedMVars := collectExprMVars v unassignedMVars
    let d' := d.setType t
    if !exactMap.contains t then exactMap := exactMap.insert t d.fvarId
    if t.isAppOfArity ``Heap.rep 7 then
      let k := (t.getArg! 0, t.getArg! 6)
      repsByHY := repsByHY.insert k ((repsByHY.getD k #[]).push d')
    else if t.isAppOfArity ``Heap.at 5 then
      let k := (t.getArg! 0, t.getArg! 3)
      atsByHA := atsByHA.insert k ((atsByHA.getD k #[]).push d')
  return { sfRef, lctxSize := lctx.decls.size, lctxDecls, unassignedMVars, hasLevelMVar, exactMap, repsByHY, atsByHA }

private def lctxMVarsUnchanged (ctx : PfinCtx) : MetaM Bool := do
  if ctx.hasLevelMVar then return false
  for mv in ctx.unassignedMVars do
    if ← mv.isAssigned then return false
  return true

/-- Exact `LocalContext` identity check so a caller-owned `PfinCtx` can never be reused across a
modified, re-asserted, or mvar-instantiated context even when `lctx.decls.size` matches. -/
private def lctxMatchesRaw (ctx : PfinCtx) (lctx : LocalContext) : Bool := Id.run do
  if lctx.decls.size != ctx.lctxSize then return false
  let mut i := 0
  for d in lctx do
    if d.isImplementationDetail then continue
    if h : i < ctx.lctxDecls.size then
      let (fv, rawTy, rawVal) := ctx.lctxDecls[i]
      if d.fvarId != fv || !(d.type == rawTy) || !(localDeclValue? d == rawVal) then return false
      i := i + 1
    else
      return false
  return i == ctx.lctxDecls.size

private def lctxMatchesM (ctx : PfinCtx) (lctx : LocalContext) : MetaM Bool := do
  if !(lctxMatchesRaw ctx lctx) then return false
  lctxMVarsUnchanged ctx

private def resolvePfinCtx (ctx? : Option PfinCtx) : MetaM PfinCtx := do
  if let some ctx := ctx? then
    if ← lctxMatchesM ctx (← getLCtx) then return ctx
  buildPfinCtx

private def lookupRepFast (ctx : PfinCtx) (t : Lean.Expr) : MetaM (Option Lean.Expr) := do
  unless t.isAppOfArity ``Heap.rep 7 do return none
  let H := t.getArg! 0; let F := t.getArg! 1; let x := t.getArg! 5; let y := t.getArg! 6
  if let some ds := ctx.repsByHY[(H, y)]? then
    for d in ds do
      if d.type.getArg! 5 == x && d.type.getArg! 1 == F then
        return some (.fvar d.fvarId)
    for d in ds do
      if d.type.getArg! 5 == x then
        if ← withReducible (isDefEq F (d.type.getArg! 1)) then
          return some (.fvar d.fvarId)
  return none

-- A model asks an `Option` by its own functions, the program by those of Lean.
@[grind =] theorem is_some_eq {T : Type u} (x : Option T) : Pion.Option.is_some x = x.isSome := by cases x <;> rfl
@[grind =] theorem is_none_eq {T : Type u} (x : Option T) : Pion.Option.is_none x = x.isNone := by cases x <;> rfl

namespace Refines
variable {Γ : Ctx} {α α' α'' β β' : Type} [Codec β] [Codec β'] {H : Heap}

theorem assoc {γ : Type} {r : Result α} {m : PionM γ} {f : γ → PionM β} {g : β → PionM β'} {Q : α → β' → Heap → Prop}
    (h : Refines Γ H r (m >>= fun x => f x >>= g) Q) : Refines Γ H r ((m >>= f) >>= g) Q := by
  rw [pionM_bind_assoc]; exact h
theorem pureB {γ : Type} {r : Result α} {a : γ} {g : γ → PionM β'} {Q : α → β' → Heap → Prop}
    (h : Refines Γ H r (g a) Q) : Refines Γ H r (pure a >>= g) Q := by
  rw [pionM_pure_bind]; exact h
/-- A constant that the model has as a value. -/
theorem constB {γ : Type} {r : Result α} {m : PionM γ} {a : γ} {g : γ → PionM β'} {Q : α → β' → Heap → Prop} (e : m = pure a)
    (h : Refines Γ H r (g a) Q) : Refines Γ H r (m >>= g) Q := by
  rw [e, pionM_pure_bind]; exact h
theorem const {r : Result α} {m : PionM β'} {a : β'} {Q : α → β' → Heap → Prop} (e : m = pure a)
    (h : Refines Γ H r (pure a) Q) : Refines Γ H r m Q := by
  rw [e]; exact h
theorem panicB {γ : Type} {r : Result α} {s : String} {g : γ → PionM β'} {Q : α → β' → Heap → Prop} :
    Refines Γ H r (panicM s >>= g) Q := by
  rw [panic_bind]; exact panic
theorem massoc {r : Result α} {f : α → Result α'} {g : α' → Result α''} {m : PionM β'} {Q : α'' → β' → Heap → Prop}
    (h : Refines Γ H (Aeneas.Std.bind r fun x => Aeneas.Std.bind (f x) g) m Q) :
    Refines Γ H (Aeneas.Std.bind (Aeneas.Std.bind r f) g) m Q := by
  have e : Aeneas.Std.bind (Aeneas.Std.bind r f) g = Aeneas.Std.bind r fun x => Aeneas.Std.bind (f x) g :=
    Aeneas.Std.bind_assoc_eq r f g
  rw [e]; exact h
theorem mpure {a : α} {f : α → Result α'} {m : PionM β'} {Q : α' → β' → Heap → Prop}
    (h : Refines Γ H (f a) m Q) : Refines Γ H (Aeneas.Std.bind (.ok a) f) m Q := by
  rw [rbind_ok]; exact h
theorem retB {r : Result α} {b : β} {Q : α → β → Heap → Prop} {a : α} (e : r = .ok a) (h : Q a b H) :
    Refines Γ H r (pure b) Q := e ▸ ret h

/-- Both sides branch, and the model goes on after its branch. -/
theorem iteB {c d : Prop} [Decidable c] [Decidable d] {r r' : Result α} {f : α → Result α'} {m m' : PionM β'}
    {Q : α' → β' → Heap → Prop} (hc : c ↔ d) (h : c → Refines Γ H (Aeneas.Std.bind r f) m Q)
    (h' : ¬ c → Refines Γ H (Aeneas.Std.bind r' f) m' Q) :
    Refines Γ H (Aeneas.Std.bind (if c then r else r') f) (if d then m else m') Q := by
  by_cases hx : c
  · rw [if_pos hx, if_pos (hc.1 hx)]; exact h hx
  · rw [if_neg hx, if_neg (fun h => hx (hc.2 h))]; exact h' hx

theorem iteR {d : Prop} [Decidable d] {r : Result α} {m m' : PionM β'}
    {Q : α → β' → Heap → Prop} (h : d → Refines Γ H r m Q)
    (h' : ¬ d → Refines Γ H r m' Q) : Refines Γ H r (if d then m else m') Q := by
  by_cases hx : d
  · rw [if_pos hx]; exact h hx
  · rw [if_neg hx]; exact h' hx

/-- The point `J` where the branches of `body` meet again. -/
theorem join {K : Type} {r : Result α'} {J : K} {body : K → PionM β'}
    {Q : α' → β' → Heap → Prop} (P : K → Prop) (h : ∀ k, P k → Refines Γ H r (body k) Q) (hJ : P J) :
    Refines Γ H r (body J) Q := h J hJ

theorem iteL {c : Prop} [Decidable c] {r r' : Result α} {m : PionM β'} {Q : α → β' → Heap → Prop}
    (h : c → Refines Γ H r m Q) (h' : ¬ c → Refines Γ H r' m Q) : Refines Γ H (if c then r else r') m Q := by
  by_cases hx : c
  · rw [if_pos hx]; exact h hx
  · rw [if_neg hx]; exact h' hx
theorem iteLB {c : Prop} [Decidable c] {r r' : Result α} {f : α → Result α'} {m : PionM β'} {Q : α' → β' → Heap → Prop}
    (h : c → Refines Γ H (Aeneas.Std.bind r f) m Q) (h' : ¬ c → Refines Γ H (Aeneas.Std.bind r' f) m Q) :
    Refines Γ H (Aeneas.Std.bind (if c then r else r') f) m Q := by
  by_cases hx : c
  · rw [if_pos hx]; exact h hx
  · rw [if_neg hx]; exact h' hx
theorem iteRt {d : Prop} [Decidable d] {r : Result α} {m m' : PionM β'} {Q : α → β' → Heap → Prop} (e : d)
    (h : Refines Γ H r m Q) : Refines Γ H r (if d then m else m') Q := by rw [if_pos e]; exact h
theorem iteRf {d : Prop} [Decidable d] {r : Result α} {m m' : PionM β'} {Q : α → β' → Heap → Prop} (e : ¬ d)
    (h : Refines Γ H r m' Q) : Refines Γ H r (if d then m else m') Q := by rw [if_neg e]; exact h
theorem iteLt {c : Prop} [Decidable c] {r r' : Result α} {m : PionM β'} {Q : α → β' → Heap → Prop} (e : c)
    (h : Refines Γ H r m Q) : Refines Γ H (if c then r else r') m Q := by rw [if_pos e]; exact h
theorem iteLf {c : Prop} [Decidable c] {r r' : Result α} {m : PionM β'} {Q : α → β' → Heap → Prop} (e : ¬ c)
    (h : Refines Γ H r' m Q) : Refines Γ H (if c then r else r') m Q := by rw [if_neg e]; exact h
theorem iteLBt {c : Prop} [Decidable c] {r r' : Result α} {f : α → Result α'} {m : PionM β'} {Q : α' → β' → Heap → Prop}
    (e : c) (h : Refines Γ H (Aeneas.Std.bind r f) m Q) : Refines Γ H (Aeneas.Std.bind (if c then r else r') f) m Q := by
  rw [if_pos e]; exact h
theorem iteLBf {c : Prop} [Decidable c] {r r' : Result α} {f : α → Result α'} {m : PionM β'} {Q : α' → β' → Heap → Prop}
    (e : ¬ c) (h : Refines Γ H (Aeneas.Std.bind r' f) m Q) : Refines Γ H (Aeneas.Std.bind (if c then r else r') f) m Q := by
  rw [if_neg e]; exact h
theorem etaP {r : Result α} {m : PionM β'} {Q : α → β' → Heap → Prop} (h : Refines Γ H r (m >>= pure) Q) : Refines Γ H r m Q :=
  (show (m >>= pure) = m from _root_.bind_pure m) ▸ h
theorem eta2 {r : Result α} {m : PionM β'} {Q : α → β' → Heap → Prop}
    (h : Refines Γ H (Aeneas.Std.bind r fun a => .ok a) (m >>= pure) Q) : Refines Γ H r m Q := by
  have e : (Aeneas.Std.bind r fun a => .ok a) = r := by
    first | exact _root_.bind_pure r | (simp; done) | exact Aeneas.Std.bind_ok r | (unfold Aeneas.Std.bind; simp; done) | grind
  rw [e] at h; exact etaP h
/-- The model ends in the operation that the program goes on after. -/
theorem etaR {r : Result α} {m : PionM β'} {Q : α → β' → Heap → Prop}
    (h : Refines Γ H (Aeneas.Std.bind r fun a => .ok a) m Q) : Refines Γ H r m Q := by
  have e : (Aeneas.Std.bind r fun a => .ok a) = r := _root_.bind_pure r
  rwa [e] at h
/-- The program computes an argument in another way. -/
theorem eqM {r : Result α} {m m' : PionM β'} {Q : α → β' → Heap → Prop} (h : Refines Γ H r m Q) (e : m' = m) :
    Refines Γ H r m' Q := e ▸ h
end Refines

/-- After a loop that may return from the function: it did (`Qr`), or its state is `t`. -/
def LoopQ {ρ ρ' σ τ : Type} (Qr : ρ → ρ' → Heap → Prop) (I : σ → τ → Heap → Prop) :
    ρ ⊕ σ → Option ρ' × τ → Heap → Prop
  | .inl r, (some r', _), H => Qr r r' H
  | .inr s, (none, t), H => I s t H
  | _, _, _ => False
/-- The state of such a loop while it runs. -/
def LoopI {ρ' σ τ : Type} (I : σ → τ → Heap → Prop) : σ → Option ρ' × τ → Heap → Prop :=
  fun s t H => t.1 = none ∧ I s t.2 H

theorem rep_plain {H : Heap} {F : Locs} {α : Type} [Plain α] {x y : α} (h : H.rep F x y) : x = y := h.rel
theorem rep_fst {H : Heap} {F : Locs} {α α' β' : Type} [Plain α] [Rep α' β'] {x y : α} {x' : α'} {y' : β'} (e : x = y)
    (h : H.rep F x' y') : H.rep F (x, x') (y, y') := ⟨⟨fun _ => 1, e, Rep.mono (fun _ hl => ⟨hl, rfl⟩) h.rel⟩, h.dom⟩
theorem rep_snd {H : Heap} {F : Locs} {α α' β' : Type} [Plain α] [Rep α' β'] {x y : α} {x' : α'} {y' : β'} (e : x = y)
    (h : H.rep F x' y') : H.rep F (x', x) (y', y) := ⟨⟨fun _ => 0, Rep.mono (fun _ hl => ⟨hl, rfl⟩) h.rel, e⟩, h.dom⟩
/-- A value without cells may be said to have some. -/
theorem rep_weak {H : Heap} {F : Locs} {α β : Type} [Rep α β] {x : α} {y : β} (h : H.rep .none x y) (hF : H.Has F) :
    H.rep F x y := ⟨Rep.mono (fun _ h => h.elim) h.rel, hF⟩
/-- What the type holds has no cells: no array, no object. -/
class NoLocs (α : Type) {β : outParam Type} [Rep α β] : Prop where
  nl : ∀ {H : Heap} {F : Locs} {x : α} {y : β}, Rep.rel H F x y → Rep.rel H Locs.none x y
instance {α : Type} [Plain α] : NoLocs α := ⟨fun h => h⟩
instance : NoLocs String := ⟨fun h => h⟩
instance : NoLocs Pion.ImmBytes := ⟨fun h => h⟩
instance {α β : Type} [Rep α β] [NoLocs α] : NoLocs (Option α) := ⟨fun {_ _ x y} h => by
  cases x <;> cases y
  · trivial
  · exact h.elim
  · exact h.elim
  · exact NoLocs.nl (α := α) h⟩
instance {α β α' β' : Type} [Rep α β] [Rep α' β'] [NoLocs α] [NoLocs α'] : NoLocs (Pion.Res α α') := ⟨fun {_ _ x y} h => by
  cases x <;> cases y
  · exact NoLocs.nl (α := α) h
  · exact h.elim
  · exact h.elim
  · exact NoLocs.nl (α := α') h⟩
theorem rep_nl {H : Heap} {F : Locs} {α β : Type} [Rep α β] [NoLocs α] {x : α} {y : β} (h : H.rep F x y) : H.rep .none x y :=
  ⟨NoLocs.nl h.rel, fun _ h => h.elim⟩
theorem rep_ite {H : Heap} {F : Locs} {α β : Type} [Rep α β] {c d : Prop} [Decidable c] [Decidable d] {x x' : α} {y y' : β}
    (hc : c ↔ d) (h : H.rep F x y) (h' : H.rep F x' y') : H.rep F (if c then x else x') (if d then y else y') := by
  by_cases e : c
  · rw [if_pos e, if_pos (hc.1 e)]; exact h
  · rw [if_neg e, if_neg (fun a => e (hc.2 a))]; exact h'
theorem rep_ifL {H : Heap} {F : Locs} {α β : Type} [Rep α β] {c : Prop} [Decidable c] {x x' : α} {y : β}
    (e : c) (h : H.rep F x y) : H.rep F (if c then x else x') y := by rw [if_pos e]; exact h
theorem rep_ifnL {H : Heap} {F : Locs} {α β : Type} [Rep α β] {c : Prop} [Decidable c] {x x' : α} {y : β}
    (e : ¬c) (h : H.rep F x' y) : H.rep F (if c then x else x') y := by rw [if_neg e]; exact h
theorem rep_ifR {H : Heap} {F : Locs} {α β : Type} [Rep α β] {c : Prop} [Decidable c] {x : α} {y y' : β}
    (e : c) (h : H.rep F x y) : H.rep F x (if c then y else y') := by rw [if_pos e]; exact h
theorem rep_ifnR {H : Heap} {F : Locs} {α β : Type} [Rep α β] {c : Prop} [Decidable c] {x : α} {y y' : β}
    (e : ¬c) (h : H.rep F x y') : H.rep F x (if c then y else y') := by rw [if_neg e]; exact h
theorem rep_none {H : Heap} {α : Type} [Plain α] {x y : α} (e : x = y) : H.rep .none x y := ⟨e, fun _ h => h.elim⟩

theorem rep_some {H : Heap} {F : Locs} {α β : Type} [Rep α β] {x : α} {y : β} (h : H.rep F (some x) (some y)) :
    H.rep F x y := ⟨h.rel, h.dom⟩
theorem rep_some' {H : Heap} {F : Locs} {α β : Type} [Rep α β] {x : α} {y : β} (h : H.rep F x y) :
    H.rep F (some x) (some y) := ⟨h.rel, h.dom⟩
theorem rep_none' {H : Heap} {α β : Type} [Rep α β] : H.rep .none (none : Option α) (none : Option β) :=
  ⟨trivial, fun _ h => h.elim⟩

theorem rep_ok {H : Heap} {F : Locs} {α β α' β' : Type} [Rep α β] [Rep α' β'] {x : α} {y : β}
    (h : H.rep F (.Ok x : Pion.Res α α') (.inl y : β ⊕ β')) : H.rep F x y := ⟨h.rel, h.dom⟩
theorem rep_err {H : Heap} {F : Locs} {α β α' β' : Type} [Rep α β] [Rep α' β'] {x : α'} {y : β'}
    (h : H.rep F (.Err x : Pion.Res α α') (.inr y : β ⊕ β')) : H.rep F x y := ⟨h.rel, h.dom⟩
theorem rep_ok' {H : Heap} {F : Locs} {α β α' β' : Type} [Rep α β] [Rep α' β'] {x : α} {y : β} (h : H.rep F x y) :
    H.rep F (.Ok x : Pion.Res α α') (.inl y : β ⊕ β') := ⟨h.rel, h.dom⟩
theorem rep_err' {H : Heap} {F : Locs} {α β α' β' : Type} [Rep α β] [Rep α' β'] {x : α'} {y : β'} (h : H.rep F x y) :
    H.rep F (.Err x : Pion.Res α α') (.inr y : β ⊕ β') := ⟨h.rel, h.dom⟩

theorem rep_optP {H : Heap} {F : Locs} {α : Type} [Plain α] {x y : Option α} (h : H.rep F x y) : x = y := by
  have h := h.rel
  cases x <;> cases y <;> first | rfl | exact h.elim | exact congrArg some h
theorem rep_optP' {H : Heap} {α : Type} [Plain α] {x y : Option α} (e : x = y) : H.rep .none x y := by
  subst e; exact ⟨by cases x <;> [trivial; exact rfl], fun _ h => h.elim⟩

/-- Takes the object that `h` tells of apart. -/
syntax "pobj_open " ident : tactic
macro_rules | `(tactic| pobj_open $_) => `(tactic| fail "no object")

theorem rep_pair_fwd {H : Heap} {F : Locs} {α β α' β' : Type} [Rep α β] [Rep α' β'] {x : α × α'} {y : β × β'}
    (h : H.rep F x y) : ∃ t : Loc → Nat, H.rep (F.Part t 0) x.1 y.1 ∧ H.rep (F.Part t 1) x.2 y.2 :=
  h.rel.elim fun t p => ⟨t, ⟨p.1, fun l hl => h.dom l hl.1⟩, ⟨p.2, fun l hl => h.dom l hl.1⟩⟩
theorem rep_mem {H : Heap} {F : Locs} {α β : Type} [Codec β] [Rep α β] {x : Pion.Array α} {a : Addr} (h : H.rep F x a) :
    F a.loc := h.rel.1
/-- An empty array. -/
theorem rep_or_pair {H : Heap} {F G : Locs} {α β α' β' : Type} [Rep α β] [Rep α' β'] {x : α} {y : β} {x' : α'} {y' : β'}
    (h : H.rep F x y) (h' : H.rep G x' y') (hd : G.Disj F) : H.rep (F.or G) (x, x') (y, y') :=
  ⟨⟨F.retag (fun _ => 0) 1, Rep.mono (fun _ hl => Locs.retag_old ⟨hl, rfl⟩) h.rel, Rep.mono (fun _ hl => Locs.retag_new hd hl) h'.rel⟩,
    fun l hl => hl.elim (h.dom l) (h'.dom l)⟩

/-- Closes `H.rep ?F x y`. -/
syntax "prep" : tactic
/-- Closes `c ↔ d` of two conditions. -/
syntax "pcond" : tactic
/-- Closes an equation of values. -/
syntax "peq" : tactic
/-- Closes what is asked of the results and the heap at the end of a path. -/
syntax "pfin" : tactic

/-- The types of the model whose values are the contents of one cell of the program. -/
private def isArr (t : Lean.Expr) : Bool :=
  t.isAppOf ``Pion.Array || t.isAppOf ``Pion.FixedArray || t.isConstOf ``Pion.Bytes || t.isAppOf ``Pion.Map
/-- Those that the program has as a list, without a cell. -/
private def isImm (t : Lean.Expr) : Bool := t.isAppOf ``Pion.ImmArray || t.isConstOf ``Pion.ImmBytes
private def isPlain (t : Lean.Expr) : MetaM Bool := do
  return (← synthInstance? (← mkAppM ``Plain #[t])).isSome
/-- `Option` of such a type is the same on both sides too. -/
private def isOptP (t : Lean.Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.isAppOfArity ``Option 1 then isPlain (t.getArg! 0) else return false

theorem rep_eqs {H : Heap} {F : Locs} {α β : Type} [Rep α β] {x x' : α} {y y' : β} (h : H.rep F x y) (e : x = x') (e' : y = y') : H.rep F x' y' :=
  e ▸ e' ▸ h
theorem rep_eqL {H : Heap} {F : Locs} {α β : Type} [Rep α β] {x x' : α} {y : β} (h : H.rep F x y) (e : x = x') :
    H.rep F x' y := e ▸ h
theorem at_eqL {H : Heap} {α : Type} [Codec α] {a : Addr} {x x' : α} (h : H.at α a x) (e : x = x') : H.at α a x' := e ▸ h
/-- `whnfCore` that also takes a field of a structure that is written out. -/
private partial def whnfField (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← whnfCore e
  let .const c _ := e.getAppFn | return e
  let some i ← getProjectionFnInfo? c | return e
  let np := (← getConstInfoCtor i.ctorName).numParams
  let xs := e.getAppArgs
  if xs.size ≤ np then return e
  let s ← whnfField xs[np]!
  let some k ← isConstructorApp? s | return e
  let some x := s.getAppArgs[k.numParams + i.i]? | return e
  whnfField (mkAppN x (xs.extract (np + 1) xs.size))
/-- An operation on numbers: `Pion.I32.mul` and the like. -/
private def isArith : Name → Bool
  | .str (.str (.str .anonymous "Pion") t) _ => ["I8", "I16", "I32", "I64", "U8", "U16", "U32", "U64"].contains t
  | _ => false
/-- Runs `x`, in which arithmetic is compared as it is written. Unfolding it to compare `a * 1000000` with
`b * 1000000` counts to a million. -/
private def keepArith {α : Type} (x : MetaM α) : MetaM α :=
  withCanUnfoldPred (fun cfg info => if isArith info.name then return false else canUnfoldDefault cfg info) x
/-- Closes `g` by a hypothesis. One that cannot be compared within the limits is not the one. -/
private def byHyp (g : MVarId) : MetaM Bool := do
  let s ← saveState
  tryCatchRuntimeEx (keepArith g.assumptionCore) fun _ => do s.restore; return false

/-- A hypothesis; arithmetic is compared as it is written. -/
elab "phyp" : tactic => do
  if ← byHyp (← getMainGoal) then replaceMainGoal [] else throwError "phyp: no hypothesis says{indentExpr (← (← getMainGoal).getType)}"

syntax "pif" : tactic
syntax "pite" : tactic
/-- Closes an equation of two values that are the same but for parts that hypotheses say are equal. -/
elab "pcongr" : tactic => do
  let rec go : Nat → MVarId → TacticM Unit
  | 0, _ => throwError "pcongr"
  | fuel + 1, g => g.withContext do
    let some (_, a, b) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "pcongr"
    let (a, b) := (← whnfField a, ← whnfField b)
    let g ← g.change (← mkEq a b)
    if a == b then g.assign (← mkEqRefl a); return
    let n := a.getAppNumArgs
    let same := n > 0 && a.getAppFn == b.getAppFn && n == b.getAppNumArgs
    -- part by part first: that is cheap, and what differs is small then
    if same then
      let s ← saveState
      try
        for g' in ← g.congrN 1 (closePre := false) (closePost := false) do go fuel g'
        return
      catch _ => s.restore
    if ← withReducible (isDefEq a b) then g.assign (← mkEqRefl a); return
    -- a pair by its parts
    if a.isAppOfArity ``Prod.mk 4 != b.isAppOfArity ``Prod.mk 4 then
      let s ← saveState
      try
        for g' in ← g.apply (← mkConstWithFreshMVarLevels ``Prod.ext) do go fuel g'
        return
      catch _ => s.restore
    if ← byHyp g then return
    for d in ← getLCtx do
      let some (_, c, e) := (← instantiateMVars d.type).consumeMData.eq? | continue
      if c == b && e == a then g.assign (← mkEqSymm (.fvar d.fvarId)); return
    -- the program tests a `Bool` where the model asks a proposition
    if a.isAppOfArity ``ite 5 && b.isAppOfArity ``ite 5 then
      let rest ← Tactic.run g (evalTactic (← `(tactic| first | (pif; first | done | peq) | pite | guarded (split <;> simp_all; done))))
      if rest.isEmpty then return
    throwError "pcongr: not known{indentExpr (← g.getType)}"
  go 12 (← getMainGoal)
  replaceMainGoal []

/-- A division of numbers of 64 bits. -/
private def is64 (x : Lean.Expr) : MetaM Bool := do
  let t ← whnfR (← inferType x.appArg!)
  return t.getAppNumArgs == 1 && (t.appArg!.isConstOf ``Aeneas.Std.IScalarTy.I64 || t.appArg!.isConstOf ``Aeneas.Std.UScalarTy.U64)

/-- Runs the tactic called `n`. -/
private def named (n : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic n with
  | .ok s => evalTactic s
  | .error e => throwError "no tactic {n}: {e}"

/-- `a.b.T` as a part of the name of a tactic. -/
private def flat (n : Name) : String :=
  "_".intercalate (n.components.map fun | .str _ s => s | n => n.toString)

/-- Closes `ys.length ≤ Rt.maxLen` for the elements of an immutable array. -/
macro "pimm" : tactic => `(tactic| first | assumption | decide | (simp only [List.length_cons, List.length_nil]; decide))

elab "prep_fail" : tactic => do throwError "prep: not known{indentExpr (← (← getMainGoal).getType)}"

/-- What the context says of a condition. -/
macro "pknow" : tactic => `(tactic| first | phyp | exact rfl | guarded grind)
/-- The program branches: what the context says, or both. -/
macro "piteR" : tactic => `(tactic| first
  | refine Refines.iteRt (by pknow) ?_ | refine Refines.iteRf (by pknow) ?_
  | (refine Refines.iteR (fun hc => ?_) (fun hc => ?_) <;> first | contradiction | skip))
/-- The model branches: what the context says, or both. -/
macro "piteL" : tactic => `(tactic| first
  | refine Refines.iteLt (by pknow) ?_ | refine Refines.iteLf (by pknow) ?_ | refine Refines.iteL (fun hc => ?_) (fun hc => ?_)
  | refine Refines.iteLBt (by pknow) ?_ | refine Refines.iteLBf (by pknow) ?_ | refine Refines.iteLB (fun hc => ?_) (fun hc => ?_))

/-- An array whose elements have no cells: its own cell is all it has, whatever is written to it. -/
private def flatArr (t : Lean.Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.isAppOfArity ``Pion.Array 1 || t.isAppOfArity ``Pion.FixedArray 1 then isPlain (t.getArg! 0) else return isArr t

/-- Proves `H.Has F` from `H.Has F`, `H.Had F`, `H.rep F ..`, or `Heap.To _ H0 H` with `H0.Has F`/`H0.Had F`. -/
private def findHasProof (H F : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let mut repFv? : Option FVarId := none
  let mut tos : Array (Lean.Expr × FVarId) := #[]
  let mut hasAny : Array (Lean.Expr × FVarId) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let u := (← instantiateMVars d.type).consumeMData
    if (u.isAppOfArity ``Heap.Has 2 || u.isAppOfArity ``Heap.Had 2) && u.getArg! 1 == F then
      let h0 := u.getArg! 0
      if h0 == H then return some (.fvar d.fvarId)
      hasAny := hasAny.push (h0, d.fvarId)
    else if repFv?.isNone && u.isAppOfArity ``Heap.rep 7 && u.getArg! 0 == H && u.getArg! 1 == F then
      repFv? := some d.fvarId
    else if u.isAppOfArity ``Heap.To 3 && u.getArg! 2 == H then
      tos := tos.push (u.getArg! 1, d.fvarId)
  if let some fv := repFv? then
    return some (← mkAppM ``Heap.rep.dom #[.fvar fv])
  for (h0, hfv) in hasAny do
    if let some (_, htFv) := tos.find? (·.1 == h0) then
      return some (← mkAppM ``Heap.To.has #[.fvar htFv, .fvar hfv])
  return none

/-- `H.Has F`, by something that is known to be in `F`. -/
elab "pdom" : tactic => do
  let g ← getMainGoal
  if ← byHyp g then replaceMainGoal []; return
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    unless t.isAppOfArity ``Heap.Has 2 && !(t.getArg! 1).hasExprMVar do throwError "pdom"
    if let some p ← findHasProof (t.getArg! 0) (t.getArg! 1) then
      g.assign p; replaceMainGoal []; return
    throwError "pdom"

private def prepIte : TacticM Bool := do
  let g ← getMainGoal
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    unless t.isAppOfArity ``Heap.rep 7 do return false
    let α ← whnfR (t.getArg! 2)
    if (← isPlain α) || (← isOptP α) then return false
    match (t.getArg! 5).consumeMData.isAppOfArity ``ite 5, (t.getArg! 6).consumeMData.isAppOfArity ``ite 5 with
    | true, true => evalTactic (← `(tactic| first
        | exact rep_ite (by pcond) (by prep) (by prep)
        | exact rep_ifL (by pknow) (by prep) | exact rep_ifnL (by pknow) (by prep)))
    | true, false => evalTactic (← `(tactic| first | exact rep_ifL (by pknow) (by prep) | exact rep_ifnL (by pknow) (by prep)))
    | false, true => evalTactic (← `(tactic| first | exact rep_ifR (by pknow) (by prep) | exact rep_ifnR (by pknow) (by prep)))
    | _, _ => return false
    return true

/-- The case that the constructor `c` stands for, in the model and in the program: a name that Lean keeps for itself has
a `_` at its end in the program. -/
private def caseName (c : Name) : String :=
  if c == ``Sum.inl then "Ok" else if c == ``Sum.inr then "Err" else
    let s := c.getString!
    if s.endsWith "_" then (s.dropEnd 1).toString else s

/-- What the context says of which case an optional value is. -/
private def optFacts : TacticM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) := do
  let mut hs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, _, b) := (← instantiateMVars d.type).consumeMData.eq? | continue
    if b.isAppOf ``Option.none || b.isAppOf ``Option.some then
      hs := hs.push (← `(Parser.Tactic.simpLemma| $(← Term.exprToSyntax (.fvar d.fvarId)):term))
  return hs

/-- Closes a goal that no run gets to: the two sides of a value are of different cases, or the conditions on the way
here exclude each other. -/
elab "pabsurd" : tactic => do
  let g ← (← getMainGoal).exfalso
  replaceMainGoal [g]
  g.withContext do
    let env ← getEnv
    let ctor (e : Lean.Expr) : Option Name := e.getAppFn.constName?.bind fun c => if env.isConstructor c then some c else none
    let known (e : Lean.Expr) : MetaM (Option (Name × Option FVarId)) := do
      if let some c := ctor e then return some (c, none)
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (_, a, b) := (← instantiateMVars d.type).consumeMData.eq? | continue
        if let some c := ctor b then if a == e || (← withReducible (isDefEq a e)) then return some (c, some d.fvarId)
      return none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t := (← instantiateMVars d.type).consumeMData
      unless t.isAppOfArity ``Heap.rep 7 do continue
      let some (cx, hx) ← known (t.getArg! 5) | continue
      let some (cy, hy) ← known (t.getArg! 6) | continue
      if caseName cy == caseName cx then continue
      let s ← saveState
      try
        let h ← Term.exprToSyntax (.fvar d.fvarId)
        let eq : Option FVarId → TacticM (TSyntax `term)
          | some e => Term.exprToSyntax (.fvar e)
          | none => `(rfl)
        evalTactic (← `(tactic| exact Heap.rep.rel (rep_eqs $h $(← eq hx) $(← eq hy))))
        return
      catch _ => s.restore
    evalTactic (← `(tactic| guarded (simp_all only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      not_or, not_true_eq_false, true_or, or_true, not_false_eq_true]; done)))

@[tactic tacticPrep] def evalPrep : Tactic := fun _ => do
  let g ← getMainGoal
  let tRaw ← g.withContext do pure (← instantiateMVars (← g.getType)).consumeMData
  let isRep := tRaw.isAppOfArity ``Heap.rep 7
  let tH := if isRep then tRaw.getArg! 0 else default
  let tF := if isRep then tRaw.getArg! 1 else default
  let tX := if isRep then tRaw.getArg! 5 else default
  let tY := if isRep then tRaw.getArg! 6 else default
  let noMVar := !tRaw.hasExprMVar
  let (matched?, sameHReps) ← g.withContext do
    let mut sameHReps : Array LocalDecl := #[]
    let mut defEqCands : Array LocalDecl := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let dt := (← instantiateMVars d.type).consumeMData
      if noMVar && dt == tRaw then
        return (some (.fvar d.fvarId), #[])
      if isRep && dt.isAppOfArity ``Heap.rep 7 && dt.getArg! 0 == tH then
        let d' := d.setType dt
        sameHReps := sameHReps.push d'
        if dt.getArg! 6 == tY && dt.getArg! 5 == tX then
          if dt.getArg! 1 == tF then
            return (some (.fvar d.fvarId), #[])
          defEqCands := defEqCands.push d'
    for d in defEqCands do
      if ← withReducible (isDefEq tF (d.type.getArg! 1)) then
        return (some (.fvar d.fvarId), #[])
    return (none, sameHReps)
  if let some p := matched? then
    g.assign p; replaceMainGoal []; return
  if ← g.withContext (byHyp g) then replaceMainGoal []; return
  -- a value chosen by a condition
  if ← prepIte then return
  g.withContext do
    let t ← whnfR tRaw
    unless t.isAppOfArity ``Heap.rep 7 do throwError "prep: not a fact of an object{indentExpr t}"
    let α ← whnfR (t.getArg! 2)
    if ← isPlain α then return ← evalTactic (← `(tactic| exact rep_none (by peq)))
    if α.isAppOfArity ``Prod 2 then
      if ← isPlain (α.getArg! 0) then return ← evalTactic (← `(tactic| exact rep_fst (by peq) (by prep)))
      if ← isPlain (α.getArg! 1) then return ← evalTactic (← `(tactic| exact rep_snd (by peq) (by prep)))
      return ← evalTactic (← `(tactic| exact rep_or_pair (by prep) (by prep) (by heap_disj)))
    if ← isOptP α then
      return ← evalTactic (← `(tactic| exact rep_optP' (by peq)))
    if α.isAppOf ``Option then
      let hs ← optFacts
      let t ← `(tactic| first | exact rep_none' | exact rep_some' (by prep) | exact rep_weak rep_none' (by pdom))
      return ← evalTactic (← `(tactic| first | $t:tactic | (simp only [$hs,*]; $t:tactic)))
    if α.isAppOf ``Pion.Res then
      return ← evalTactic (← `(tactic| first | exact rep_ok' (by prep) | exact rep_err' (by prep)))
    if α.isConstOf ``String then return ← evalTactic (← `(tactic| exact rep_str (by peq) (by pimm)))
    if isImm α then
      return ← evalTactic (← `(tactic| first | exact rep_imm (by peq) (by pimm) | exact rep_immB (by peq) (by pimm)))
    if isArr α then
      -- of a cell just written it is known by the field, in the goal it may still be one of the whole value
      let y ← whnfR (t.getArg! 6)
      if y != t.getArg! 6 then replaceMainGoal [← g.change (mkApp t.appFn! y)]
      -- what is known of the same cells may name a part differently
      let x ← whnfField (t.getArg! 5)
      let cands ← if isRep && t.getArg! 0 == tH then
          pure sameHReps
        else do
          let mut arr := #[]
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            let dt := (← instantiateMVars d.type).consumeMData
            if dt.isAppOfArity ``Heap.rep 7 && dt.getArg! 0 == t.getArg! 0 then
              arr := arr.push (d.setType dt)
          pure arr
      for d in cands do
        let u := d.type
        -- a field may be written by its name or by its number
        unless ← withReducible (isDefEq (u.getArg! 6) y) do continue
        unless (← whnfField (u.getArg! 5)).getAppFn == x.getAppFn do continue
        let s ← saveState
        try
          let h ← Term.exprToSyntax (.fvar d.fvarId)
          return ← evalTactic (← `(tactic| exact rep_eqL $h (by pcongr)))
        catch _ => s.restore
      return ← evalTactic (← `(tactic| first | exact rep_nil (by assumption) | prep_fail))
    let β ← whnfR (t.getArg! 3)
    if β.isAppOf ``Addr then
      let .const T _ := α.getAppFn | throwError "prep: no object"
      return ← named s!"pclose_{flat T}"
    let y ← whnfR (t.getArg! 6)
    match y.getAppFn with
    | .const (.str T0 c) _ => if (← getEnv).isConstructor y.getAppFn.constName! then
        let s ← saveState
        let T := flat (T0.replacePrefix `Pt .anonymous)
        try return ← named s!"pclose_{T}_{c}"
        catch e =>
          s.restore
          let F := t.getArg! 1
          if F.hasExprMVar || F.isConstOf ``Locs.none then throw e
          if let some p ← findHasProof (t.getArg! 0) F then
            let h ← Term.exprToSyntax p
            return ← evalTactic (← `(tactic| exact rep_weak (by prep) $h))
          throw e
    | _ => pure ()
    throwError "prep: not known{indentExpr t}"

/-- An argument of a refinement theorem. -/
private def evalPargWith (ctx? : Option PfinCtx) : TacticM Unit := do
  let g ← getMainGoal
  let tc ← g.withContext do pure (← instantiateMVars (← g.getType)).consumeMData
  if tc.isAppOfArity ``Locs.Disj 2 && !(tc.getAppArgs.any (·.getAppFn.isMVar)) then
    let ctx ← g.withContext (resolvePfinCtx ctx?)
    let sf ← g.withContext ctx.getSF
    if let some p ← g.withContext (sf.disj? (tc.getArg! 0) (tc.getArg! 1)) then
      g.assign p; replaceMainGoal []; return
    throwError "heap_disj: not known{indentExpr tc}"
  else if tc.isAppOf ``Heap.rep then
    if let some ctx := ctx? then
      if ← g.withContext (do lctxMatchesM ctx (← getLCtx)) then
        if !tc.hasExprMVar then
          if let some fv := ctx.exactMap[tc]? then
            g.assign (.fvar fv); replaceMainGoal []; return
        if let some p ← g.withContext (lookupRepFast ctx tc) then
          g.assign p; replaceMainGoal []; return
    evalTactic (← `(tactic| prep))
  else
    if !tc.hasExprMVar then
      if let some ctx := ctx? then
        if ← g.withContext (do lctxMatchesM ctx (← getLCtx)) then
          if let some fv := ctx.exactMap[tc]? then
            g.assign (.fvar fv); replaceMainGoal []; return
    evalTactic (← `(tactic| first | phyp | pdiv | pknow))

elab "parg" : tactic => evalPargWith none

theorem u8OfByte_inj {a b : UInt8} (h : Pion.StringBuilder.u8OfByte a = Pion.StringBuilder.u8OfByte b) : a = b := by
  have h' : a.toBitVec = b.toBitVec := congrArg Aeneas.Std.UScalar.bv h
  exact UInt8.toBitVec_inj.1 h'
theorem lit_inj {a b : String} : (Str.lit a = Str.lit b) = (a = b) := propext ⟨fun h => by
  have h1 : a.toUTF8.data.toList.map Pion.StringBuilder.u8OfByte = b.toUTF8.data.toList.map Pion.StringBuilder.u8OfByte :=
    congrArg Str.bytes h
  have h2 := List.map_injective_iff.2 (fun _ _ => u8OfByte_inj) h1
  have h3 : a.toUTF8 = b.toUTF8 := ByteArray.ext (Array.ext' h2)
  exact String.toByteArray_inj.1 h3, fun h => h ▸ rfl⟩

theorem rt_eq_lit {a b : String} : Rt.eq (Str.lit a) (Str.lit b) = (a == b) := by
  rw [Bool.eq_iff_iff, Rt.eq_iff, lit_inj, beq_iff_eq]

theorem iff_dec {p q : Prop} [Decidable q] (e : p = q) : p ↔ decide q = true := by subst e; simp only [decide_eq_true_eq]

macro_rules | `(tactic| pcond) => `(tactic| first
  | guarded (with_reducible exact Iff.rfl)
  | guarded (with_reducible exact decide_eq_true_iff.symm)
  | guarded (simp only [decide_eq_true_eq, beq_iff_eq, Rt.eq_iff, lit_inj, isNone_dKey, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, bne_iff_ne, ne_eq, ge_iff_le, gt_iff_lt]; done)
  | guarded (exact iff_dec (by pcongr))
  | guarded (exact iff_of_eq (by pcongr))
  | guarded (simp [Rt.eq_iff, lit_inj, bne]; done)
  | guarded (simp [Rt.eq_beq, bne]; done)
  | guarded (simp [rt_eq_lit, bne]; done)
  | guarded grind)

/-- `if c ..` where the context has `c` or `¬ c`: the side of it. -/
elab_rules : tactic | `(tactic| pif) => do
  let g ← getMainGoal
  g.withContext do
    let some (_, a, b) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "no equation"
    for e in [a, b] do
      unless e.isAppOfArity ``ite 5 do continue
      let c := e.getArg! 1
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        let pos := t == c; let neg := t.not? == some c
        if pos || neg then
          let h ← Term.exprToSyntax (.fvar d.fvarId)
          let r ← if pos then `(tactic| rw [if_pos $h]) else `(tactic| rw [if_neg $h])
          return ← evalTactic r
    throwError "nothing known of the conditions"

elab_rules : tactic | `(tactic| pite) => do
  let some (_, a, b) := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData.eq? | throwError "no equation"
  unless a.isAppOfArity ``ite 5 && b.isAppOfArity ``ite 5 do throwError "no branches"
  evalTactic (← `(tactic| exact ite_congr (propext (by pcond)) (fun _ => by peq) (fun _ => by peq)))

/-- No run gets here: a condition on the way is false once its numbers are known. -/
elab "pabsurd2" : tactic => do
  let g ← getMainGoal
  g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t := (← instantiateMVars d.type).consumeMData
      unless ← isProp t do continue
      if t.hasFVar then continue
      let s ← saveState
      try
        let h ← Term.exprToSyntax (.fvar d.fvarId)
        evalTactic (← `(tactic| exact absurd $h (by decide)))
        return
      catch _ => s.restore
    throwError "pabsurd2"

/-- A positive divisor. -/
theorem divOk_pos {ty : Aeneas.Std.IScalarTy} {x y : Aeneas.Std.IScalar ty} (h : 0 < y.val) : DivOk x y := by
  have e : y.val = y.bv.toInt := rfl
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [e, h0] at h; simp at h
  · rw [e, h1.2, BitVec.toInt_allOnes] at h; split at h <;> omega
theorem bv_ne {ty : Aeneas.Std.UScalarTy} {y : Aeneas.Std.UScalar ty} (h : 0 < y.val) : y.bv ≠ 0 := fun e => by
  have e' : y.val = y.bv.toNat := rfl
  rw [e', e] at h; simp at h
/-- A divisor that is converted, or a difference. -/
theorem conv_ne {z : Aeneas.Std.I32} (h : z.bv ≠ 0) : (Pion.I64.to_uint64 (Pion.I32.to_int64 z)).bv ≠ 0 := fun e => h (by
  have h1 : ((z.bv.signExtend 64).signExtend 64) = 0#64 := e
  have h2 := congrArg BitVec.toInt h1
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)] at h2
  exact BitVec.eq_of_toInt_eq (by simpa using h2))
theorem conv_ne' {z : Aeneas.Std.I32} (h : z.bv ≠ 0) : (Pion.I32.to_int64 z).bv ≠ 0 := fun e => h (by
  have h2 := congrArg BitVec.toInt (show z.bv.signExtend 64 = 0#64 from e)
  rw [BitVec.toInt_signExtend_of_le (by decide)] at h2
  exact BitVec.eq_of_toInt_eq (by simpa using h2))
theorem sub_ne {x y : Aeneas.Std.I32} (h : x ≠ y) : (Pion.I32.sub x y).bv ≠ 0 := fun e => h (by
  have h1 : x.bv - y.bv = 0#32 := e
  have h2 : x.bv = y.bv := by
    have := congrArg (· + y.bv) h1
    simpa [BitVec.sub_add_cancel] using this
  cases x; cases y; cases h2; rfl)
/-- `f a = ok x` in the context, where `f` only chooses between values: says what `x` is. -/
elab "pcalls" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut g := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, a, b) := (← instantiateMVars d.type).consumeMData.eq? | continue
      unless b.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
      let .const c _ := a.getAppFn | continue
      if [`Aeneas, `Pion, `PionLean].contains c.getRoot then continue
      let some v ← delta? a | continue
      let v ← Core.betaReduce v
      -- no steps
      if (v.find? fun e => e.isAppOf ``Aeneas.Std.bind || e.isAppOf ``Bind.bind || e.isAppOf ``Aeneas.Std.loop).isSome then continue
      if (v.find? (·.isAppOf ``ite)).isNone then continue
      let (_, g') ← g.note (← mkFreshUserName `call) d.toExpr (← mkEq v b)
      g := g'
    replaceMainGoal [g]
private def isNum (α : Lean.Expr) : MetaM Bool := do
  let α ← whnfR α
  return α.isAppOf ``Aeneas.Std.IScalar || α.isAppOf ``Aeneas.Std.UScalar || α.isConstOf ``Bool || α.isAppOf ``Aeneas.Std.Result || α.isConstOf ``Nat || α.isConstOf ``Int
/-- A statement of numbers. -/
private partial def tells (t : Lean.Expr) : MetaM Bool := do
  let t := t.consumeMData
  if let some (α, _, _) := t.eq? then return ← isNum α
  if let some (α, _, _) := t.ne? then return ← isNum α
  if let some t := t.not? then return ← tells t
  if t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2 then return (← tells (t.getArg! 0)) || (← tells (t.getArg! 1))
  return [``LT.lt, ``LE.le, ``GE.ge, ``GT.gt].any (t.isAppOf ·)
/-- Forgets what says nothing of the numbers that the goal is about. -/
elab "pnarrow" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut nums : FVarIdSet := {}
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isNum (← instantiateMVars d.type)) then nums := nums.insert d.fvarId
    let ns := nums
    let all (e : Lean.Expr) : FVarIdSet := (Lean.collectFVars {} e).fvarSet
    -- two numbers of one object say nothing of each other
    let own (e : Lean.Expr) : FVarIdSet := (all e).toArray.foldl (fun s x => if ns.contains x then s.insert x else s) {}
    let goal ← instantiateMVars (← g.getType)
    let vars := if (own goal).isEmpty then all else own
    let mut hs : Array (FVarId × FVarIdSet) := #[]
    let mut out : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless ← isProp t do continue
      if ← tells t then hs := hs.push (d.fvarId, vars t) else out := out.push d.fvarId
    let mut known := vars goal
    if known.isEmpty then known := hs.foldl (fun s (_, vs) => vs.toArray.foldl (·.insert ·) s) known
    for _ in [0:3] do
      for (_, vs) in hs do
        if vs.toArray.any known.contains then known := vs.toArray.foldl (·.insert ·) known
    for (h, vs) in hs do unless vs.toArray.any known.contains do out := out.push h
    replaceMainGoal [← g.tryClearMany out]

/-- A number is positive by the conditions on the way here. -/
macro "pnum" : tactic => `(tactic| first
  | scalar_tac
  | (pcalls
     simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
      not_or, not_and, not_le, not_lt, Pion.I32.to_int64] at *
     (repeat' split at *)
     all_goals (try simp only [Aeneas.Std.Result.ok.injEq] at *)
     all_goals scalar_tac)
  | (simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
      not_or, not_and, Pion.I32.to_int64] at *; scalar_tac))
/-- A choice between divisors. -/
theorem ite_ne {ty : Aeneas.Std.UScalarTy} {c : Prop} [Decidable c] {a b : Aeneas.Std.UScalar ty} (ha : c → a.bv ≠ 0) (hb : ¬ c → b.bv ≠ 0) :
    (if c then a else b).bv ≠ 0 := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h
theorem ite_divOk {ty : Aeneas.Std.IScalarTy} {c : Prop} [Decidable c] {x a b : Aeneas.Std.IScalar ty} (ha : c → DivOk x a) (hb : ¬ c → DivOk x b) :
    DivOk x (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h
/-- A length is not negative. -/
theorem len_nonneg {k : Nat} {n : Aeneas.Std.I32} (h : Pion.lengthOf k = .ok n) : 0 ≤ n.val := by
  unfold Pion.lengthOf at h
  split at h
  · simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h; simp
  · simp at h
/-- What is known of a length: `xs.length = ok n`. -/
elab "plens" : tactic => do
  let mut g ← getMainGoal
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).consumeMData.eq? | continue
    unless b.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
    let .const (.str (.str (.str .anonymous "Pion") _) "length") _ := a.getAppFn | continue
    g ← g.withContext do
      let p ← mkAppOptM ``len_nonneg #[none, some (b.getArg! 1), some d.toExpr]
      return (← g.note (← mkFreshUserName `len) p).2
  replaceMainGoal [g]
elab "pdiv_fail" : tactic => do throwError "pdiv: not known{indentExpr (← (← getMainGoal).getType)}"
syntax "pdivlit" : tactic
macro_rules | `(tactic| pdivlit) => `(tactic| first
  | exact (by decide : _ ≠ _)
  | exact ⟨by decide, fun h => absurd h.2 (by decide)⟩
  | (refine ite_ne (fun hc => ?_) (fun hc => ?_) <;> pdivlit)
  | (refine ite_divOk (fun hc => ?_) (fun hc => ?_) <;> pdivlit)
  | exact divOk_pos (by pnarrow; plens; guarded pnum)
  | exact bv_ne (by pnarrow; plens; guarded pnum))
macro_rules | `(tactic| pdiv) => `(tactic| first
  | phyp
  | exact (by decide : _ ≠ _)
  | exact ⟨by decide, fun h => absurd h.2 (by decide)⟩
  | pdivlit
  | ((first | apply conv_ne | apply conv_ne' | skip); apply sub_ne; intro h; subst h; pabsurd2)
  | guarded ((repeat' split) <;> decide)
  | pdiv_fail)

/-- The elements of a literal, one by one. -/
theorem rep_noLocs {H : Heap} {F : Locs} {α β : Type} [Rep α β] {x : α} {y : β} (h : H.rep F x y) (e : ∀ l, ¬ F l) : Rep.rel H Locs.none x y :=
  Rep.mono (fun l h => (e l h).elim) h.rel
macro "plit" : tactic => `(tactic| ((try dsimp only); repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons (rep_noLocs (by prep) (by intro l h; simp only [Locs.or, Locs.none, or_self] at h)) ?_))
elab "peq_fail" : tactic => do throwError "peq: not known{indentExpr (← (← getMainGoal).getType)}"

macro_rules | `(tactic| peq) => `(tactic| first
  | guarded (with_reducible rfl)
  | guarded assumption
  | guarded pcongr
  | guarded (pif; first | done | peq)
  | guarded pite
  | guarded (exact Rt.eq_beq.symm)
  | guarded (simp only [rt_eq_lit]; done)
  | guarded (with_reducible_and_instances rfl)
  | guarded (simp only [Rt.eq_beq, isNone_dKey, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]; done)
  | guarded (simp [Rt.eq_beq, bne]; done)
  | guarded (split <;> simp_all; done)
  | guarded grind
  | peq_fail)

private def evalPfinCore (g : MVarId) (t : Lean.Expr) : TacticM Unit := do
    match t.getAppFn.constName? with
    | some ``True => evalTactic (← `(tactic| exact True.intro))
    | some ``And =>
      -- the first half says what the sets are
      let [a, b] ← g.applyConst ``And.intro | throwError "pfin"
      let rest ← getGoals
      setGoals [a]; evalTactic (← `(tactic| pfin))
      let more ← getGoals
      setGoals [b]; evalTactic (← `(tactic| pfin))
      setGoals (more ++ (← getGoals) ++ rest.tail!)
    | some ``Exists => evalTactic (← `(tactic| (apply Exists.intro; pfin)))
    | some ``Ok => evalTactic (← `(tactic| first
        | exact Ok.plain (by phyp) (by peq)
        | exact Ok.mk (by phyp) ⟨_, by prep, by heap_from⟩))
    | some ``Heap.rep => evalTactic (← `(tactic| prep))
    | some ``Heap.From => evalTactic (← `(tactic| heap_from))
    | some ``Heap.at =>
      let ar := t.getAppArgs
      for d in ← getLCtx do
        let u := (← instantiateMVars d.type).consumeMData
        unless u.isAppOfArity ``Heap.at 5 && ar.size == 5 && u.getArg! 0 == ar[0]! && u.getArg! 3 == ar[3]! do continue
        return ← evalTactic (← `(tactic| exact at_eqL $(← Term.exprToSyntax d.toExpr) (by peq)))
      throwError "pfin: nothing says{indentExpr t}"
    | some ``Locs.Disj => evalTactic (← `(tactic| heap_disj))
    | some ``Eq => evalTactic (← `(tactic| peq))
    | _ => throwError "pfin: nothing says{indentExpr t}"

private partial def evalPfinFast (ctx : PfinCtx) (g : MVarId) : TacticM Unit := do
  let t0 ← g.withContext do pure (← instantiateMVars (← g.getType)).consumeMData
  if !t0.hasExprMVar then
    if let some fv := ctx.exactMap[t0]? then
      g.assign (.fvar fv); return
  match t0.getAppFn.constName? with
  | some ``True =>
    if t0.isConstOf ``True then g.assign (mkConst ``True.intro); return
  | some ``And =>
    if t0.isAppOfArity ``And 2 then
      let [a, b] ← g.withContext (g.applyConst ``And.intro) | throwError "pfin: And.intro"
      evalPfinFast ctx a
      let ctxB ← if ← lctxMVarsUnchanged ctx then pure ctx else b.withContext buildPfinCtx
      evalPfinFast ctxB b
      return
  | some ``Exists =>
    if t0.isAppOfArity ``Exists 2 then
      match ← g.withContext (g.applyConst ``Exists.intro) with
      | a :: ws =>
        evalPfinFast ctx a
        for w in ws do
          unless ← w.isAssigned do throwError "pfin: unsolved Exists witness"
        return
      | [] => throwError "pfin: Exists.intro"
  | some ``Heap.From =>
    if t0.isAppOfArity ``Heap.From 3 then
      let a := t0.getAppArgs
      if !(a.any (·.getAppFn.isMVar)) then
        let sf ← g.withContext ctx.getSF
        if let some p ← g.withContext (sf.from? a[0]! a[1]! a[2]!) then
          g.assign p; return
        throwError "heap_from: not known{indentExpr t0}"
  | some ``Locs.Disj =>
    if t0.isAppOfArity ``Locs.Disj 2 then
      let a := t0.getAppArgs
      if !(a.any (·.getAppFn.isMVar)) then
        let sf ← g.withContext ctx.getSF
        if let some p ← g.withContext (sf.disj? a[0]! a[1]!) then
          g.assign p; return
        throwError "heap_disj: not known{indentExpr t0}"
  | some ``Eq =>
    if t0.isAppOfArity ``Eq 3 then
      let x := t0.getArg! 1; let y := t0.getArg! 2
      if x == y then
        g.assign (← g.withContext (mkEqRefl x)); return
  | some ``Heap.rep =>
    if let some p ← g.withContext (lookupRepFast ctx t0) then
      g.assign p; return
    setGoals [g]
    evalTactic (← `(tactic| prep))
    return
  | some ``Heap.at =>
    if t0.isAppOfArity ``Heap.at 5 then
      let ar := t0.getAppArgs
      for d in ctx.atsByHA.getD (ar[0]!, ar[3]!) #[] do
        if d.type.getArg! 4 == ar[4]! then
          g.assign (.fvar d.fvarId); return
      for d in ctx.atsByHA.getD (ar[0]!, ar[3]!) #[] do
        let s ← saveState
        try
          setGoals [g]
          evalTactic (← `(tactic| exact at_eqL $(← Term.exprToSyntax d.toExpr) (by peq)))
          return
        catch _ => s.restore
      throwError "pfin: nothing says{indentExpr t0}"
  | _ => pure ()
  let t ← g.withContext (whnfR t0)
  if !t.hasExprMVar && t != t0 then
    if let some fv := ctx.exactMap[t]? then
      g.assign (.fvar fv); return
  if ← g.withContext (byHyp g) then return
  setGoals [g]
  evalPfinCore g t

@[tactic tacticPfin] def evalPfin : Tactic := fun _ => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).filter (· != g)
  let ctx ← g.withContext buildPfinCtx
  evalPfinFast ctx g
  setGoals rest

private structure RGoal where
  Γ : Lean.Expr
  α : Lean.Expr
  β : Lean.Expr
  H : Lean.Expr
  r : Lean.Expr
  m : Lean.Expr
  Q : Lean.Expr
  all : Lean.Expr

private def getR (g : MVarId) : MetaM RGoal := do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  unless t.isAppOfArity ``Refines 8 do throwError "prefine: not a refinement"
  let a := t.getAppArgs
  return { Γ := a[0]!, α := a[1]!, β := a[2]!, H := a[4]!, r := a[5]!, m := a[6]!, Q := a[7]!, all := t }

private def setR (g : MVarId) (t : Lean.Expr) (r m : Lean.Expr) : MetaM MVarId := do
  let a := t.getAppArgs
  g.replaceTargetDefEq (mkAppN t.getAppFn ((a.set! 5 r).set! 6 m))

/-- `x >>= f` as `(x, f)`. -/
private def bind? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  if e.isAppOfArity ``Bind.bind 6 then some (e.getArg! 4, e.getArg! 5) else none
private def mbind? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  if e.isAppOfArity ``Aeneas.Std.bind 4 then some (e.getArg! 2, e.getArg! 3) else none
private def isPure (e : Lean.Expr) : Bool := e.isAppOfArity ``Pure.pure 4

private def isFn (t : Lean.Expr) : Bool := t.consumeMData.isForall

/-- `match` on a constructor, without touching the alternatives. -/
private def redMatch (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if let .const (.str _ "uncurry") _ := e.getAppFn then
    let xs0 := e.getAppArgs
    if xs0.size ≥ 5 then
      let p ← whnfR xs0[4]!
      if p.isAppOfArity ``Prod.mk 4 then
        return some (mkAppN xs0[3]! (#[p.getArg! 2, p.getArg! 3] ++ xs0.extract 5 xs0.size)).headBeta
    return none
  let some a ← matchMatcherApp? e | return none
  let ds ← a.alts.mapM fun x => return (`alt, fun _ => inferType x)
  withLocalDeclsD ds fun xs => do
    let r ← whnfD { a with alts := xs, remaining := #[] }.toExpr
    let some i := xs.findIdx? (· == r.getAppFn) | return none
    return some ((mkAppN a.alts[i]! (r.getAppArgs ++ a.remaining)).headBeta)

/-- Head form of a program without the lets of values; the points where branches meet stay. -/
private partial def headP (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData.headBeta
  match e with
  | .letE _ t v b _ => if isFn t then return e else headP (b.instantiate1 v)
  | _ =>
    if let some (x, _) := bind? e then
      let x' ← headP x
      if x' == x then return e
      match x' with
      | .letE n t v b nd =>
        let a := e.getAppArgs
        return .letE n t v (mkAppN e.getAppFn (a.set! 4 b |>.set! 5 (a[5]!.liftLooseBVars 0 1))) nd
      | _ => return mkAppN e.getAppFn (e.getAppArgs.set! 4 x')
    match ← redMatch e with
    | some e' => headP e'
    | _ =>
      match e.getAppFn with
      | .proj .. => let e' ← whnfCore e; if e' == e then return e else headP e'
      | _ => return e

/-- `f_loop0`: what the model calls the loops of `f`. A function may be called `is_loopback`. -/
private def isLoop (n : String) : Bool :=
  let l := n.splitOn "_loop"
  l.length > 1 && l.getLast!.isNat

private partial def headM (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData.headBeta
  match e with
  | .letE _ _ v b _ => headM (b.instantiate1 v)
  | _ =>
    if let some (x, _) := mbind? e then
      let x' ← headM x
      return if x' == x then e else mkAppN e.getAppFn (e.getAppArgs.set! 2 x')
    match ← redMatch e with
    | some e' => headM e'
    | _ =>
      if let .const n _ := e.getAppFn then
        if n.isStr && (n.getString! == "body" || isLoop n.getString!) then
          if let some e' ← delta? e then return ← headM e'.headBeta
      return e

/-- `redMatch` with its proof. The alternatives are variables while it is checked: comparing the match with an `if`
it reduces to, the kernel may look at the condition first, and count a constant of 64 bits down to zero. -/
private def redMatchEq (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if let .const (.str _ "uncurry") _ := e.getAppFn then
    let xs := e.getAppArgs
    unless xs.size == 5 do return none
    let p ← whnfR xs[4]!
    unless p.isAppOfArity ``Prod.mk 4 do return none
    let ab := #[p.getArg! 2, p.getArg! 3]
    let h ← withLocalDeclD `f (← inferType xs[3]!) fun f => do
      let l := mkAppN e.getAppFn (xs.set! 3 f)
      mkLambdaFVars #[f] (← mkExpectedTypeHint (← mkEqRefl l) (← mkEq l (mkAppN f ab)))
    return some ((mkAppN xs[3]! ab).headBeta, mkApp h xs[3]!)
  let some a ← matchMatcherApp? e | return none
  unless a.remaining.isEmpty do return none
  let ds ← a.alts.mapM fun x => return (`alt, fun _ => inferType x)
  withLocalDeclsD ds fun xs => do
    let l := { a with alts := xs }.toExpr
    let r ← whnfD l
    let some i := xs.findIdx? (· == r.getAppFn) | return none
    let h ← mkExpectedTypeHint (← mkEqRefl l) (← mkEq l r)
    return some ((mkAppN a.alts[i]! r.getAppArgs).headBeta, mkAppN (← mkLambdaFVars xs h) a.alts)

/-- The match at the head of a program: what it reduces to, the proof, and what stands around it. -/
private partial def headMatch (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × (Lean.Expr → Lean.Expr))) := do
  let e := e.consumeMData.headBeta
  match e with
  | .letE _ _ v b _ => headMatch (b.instantiate1 v)
  | _ =>
    let at? := if (mbind? e).isSome then some 2 else if (bind? e).isSome then some 4 else none
    if let some i := at? then
      let some (e', h, f) ← headMatch (e.getArg! i) | return none
      return some (e', h, fun z => mkAppN e.getAppFn (e.getAppArgs.set! i (f z)))
    let some (e', h) ← redMatchEq e | return none
    return some (e', h, id)

/-- Reduces the matches at the head of argument `i` of the goal, a `Refines`. -/
private partial def redHead (g : MVarId) (i : Nat) : MetaM MVarId := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.getAppNumArgs ≤ i then return g
  let some (e', h, f) ← headMatch (t.getArg! i) | return g
  let put (z : Lean.Expr) := mkAppN t.getAppFn (t.getAppArgs.set! i (f z))
  let P := Lean.Expr.lam `z (← inferType e') ((put (.fvar ⟨`z⟩)).abstract #[.fvar ⟨`z⟩]) .default
  let g' ← mkFreshExprSyntheticOpaqueMVar (put e') (← g.getTag)
  g.assign (← mkEqMPR (← mkCongrArg P h) g')
  redHead g'.mvarId! i

/-- Whether the program comes to an `if`. -/
private partial def atIte (e : Lean.Expr) : Bool :=
  if let some (x, _) := bind? e then atIte x else if let some (x, _) := mbind? e then atIte x else e.isAppOf ``ite

/-- How many elements a literal has. -/
private partial def listLen (e : Lean.Expr) (env : List Lean.Expr := []) : Option Nat :=
  match e with
  | .mdata _ e => listLen e env
  | .letE _ _ v b _ => listLen (b.instantiate1 v) env
  | _ => if e.isAppOfArity ``List.cons 3 then (listLen (e.getArg! 2) env).map (· + 1) else if e.isAppOf ``List.nil then some 0 else none

/-- `(a, b).1` and the like, anywhere in `e`. -/
private def hasProj (env : Environment) (e : Lean.Expr) : Bool := (e.find? fun e => isRed env e).isSome
where isRed (env : Environment) (e : Lean.Expr) : Bool := match e with
  | .proj _ _ x => (x.consumeMData.getAppFn.constName?.map env.isConstructor).getD false
  | .app f x => match f.getAppFn.constName?, x.consumeMData.getAppFn.constName? with
    | some n, some c => env.isConstructor c && (match env.getProjectionFnInfo? n with
      | some i => !i.fromClass && f.getAppNumArgs == i.numParams | none => false)
    | _, _ => false
  | _ => false
private def redProj (e : Lean.Expr) : MetaM Lean.Expr := do
  let env ← getEnv
  unless hasProj env e do return e
  Core.transform e (post := fun e => do
    let mut e := e
    if let .proj _ i x := e then
      if let some c := x.consumeMData.getAppFn.constName? then if let some (.ctorInfo ci) := env.find? c then
        let xc := x.consumeMData
        if xc.getAppNumArgs > ci.numParams + i then
          return .done (xc.getArg! (ci.numParams + i))
    if e.isApp then if let some n := e.getAppFn.constName? then if let some i := env.getProjectionFnInfo? n then
      if !i.fromClass && e.getAppNumArgs > i.numParams then
        let x := (e.getArg! i.numParams).consumeMData
        if let some c := x.getAppFn.constName? then if env.isConstructor c && x.getAppNumArgs > i.numParams + i.i then
          e := (mkAppN (x.getArg! (i.numParams + i.i)) (e.getAppArgs.extract (i.numParams + 1) e.getAppNumArgs)).headBeta
          return .done e
    return .done e)
/-- The goal and all that is known, without them. -/
private def redProjAll (g : MVarId) : MetaM MVarId := g.withContext do
  let env ← getEnv
  let mut g := g
  let t ← instantiateMVars (← g.getType)
  if hasProj env t then g ← g.replaceTargetDefEq (← redProj t)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if hasProj env t then g ← g.replaceLocalDeclDefEq d.fvarId (← redProj t)
  return g

/-- Components of a tuple and how to get them from `s`. -/
private partial def comps (e s : Lean.Expr) : MetaM (List (Lean.Expr × Lean.Expr)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Prod.mk 4 then
    return (e.getArg! 2, ← mkAppM ``Prod.fst #[s]) :: (← comps (e.getArg! 3) (← mkAppM ``Prod.snd #[s]))
  else return [(e, s)]

/-- A field of a variable. -/
private def isPart (y : Lean.Expr) : MetaM Bool := do
  if y.isProj then return true
  let .const n _ := y.getAppFn | return false
  return (← isProjectionFn n) && y.isApp && !y.appArg!.isApp

private structure Facts where
  S : Lean.Expr
  H0 : Lean.Expr
  reps : Array LocalDecl
  cells : Array LocalDecl
  sets : Array LocalDecl
  hass : Array LocalDecl
  had : Array Lean.Expr := #[]
  /-- `G a.loc` for the `a` of the second place. -/
  mems : Array (Lean.Expr × Lean.Expr) := #[]

private def facts (H : Lean.Expr) : MetaM Facts := do
  let mut r : Facts := { S := default, H0 := default, reps := #[], cells := #[], sets := #[], hass := #[] }
  let mut ok := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let d := d.setType t
    if t.isAppOfArity ``Heap.To 3 && t.getArg! 2 == H then r := { r with S := t.getArg! 0, H0 := t.getArg! 1 }; ok := true
    else if t.isAppOfArity ``Heap.rep 7 && t.getArg! 0 == H then r := { r with reps := r.reps.push d }
    else if t.isAppOfArity ``Heap.at 5 && t.getArg! 0 == H then r := { r with cells := r.cells.push d }
    else if t.isAppOfArity ``Heap.Has 2 && t.getArg! 0 == H then r := { r with hass := r.hass.push d }
    else if t.isAppOfArity ``Heap.Had 2 then r := { r with had := r.had.push (t.getArg! 1) }
    else if t.isAppOfArity ``Locs.Disj 2 || t.isAppOfArity ``Heap.From 3 then r := { r with sets := r.sets.push d }
    else if t.isApp && t.appArg!.isAppOfArity ``Addr.loc 1 && !t.isAppOf ``Locs.one && !t.isAppOf ``Not then
      r := { r with mems := r.mems.push (t.appFn!, t.appArg!.appArg!) }
  unless ok do throwError "prefine: no `Heap.To S H₀ H`"
  return r

/-- Two sets that `heap_disj` tells apart. -/
private partial def apart (fs : Facts) (a b : Lean.Expr) (fuel : Nat := 12) : Bool := Id.run do
  if fuel == 0 then return false
  if a.isAppOfArity ``Locs.or 2 then return apart fs (a.getArg! 0) b fuel && apart fs (a.getArg! 1) b fuel
  if b.isAppOfArity ``Locs.or 2 then return apart fs a (b.getArg! 0) fuel && apart fs a (b.getArg! 1) fuel
  let up (a : Lean.Expr) : List Lean.Expr := go a 8
  let us := up a; let bs := up b
  for x in us do
    for y in bs do
      if x.isAppOfArity ``Locs.Part 3 && y.isAppOfArity ``Locs.Part 3 && x.getArg! 0 == y.getArg! 0 && x.getArg! 1 == y.getArg! 1
          && x.getArg! 2 != y.getArg! 2 then return true
      for f in fs.sets do
        if f.type.isAppOfArity ``Locs.Disj 2 then
          let p := f.type.getArg! 0; let q := f.type.getArg! 1
          if (inOr p x).isSome && (inOr q y).isSome || (inOr p y).isSome && (inOr q x).isSome then return true
  for (xs, ys) in [(us, bs), (bs, us)] do
    for y in ys do
      if fs.had.contains y then
        for x in xs do
          for f in fs.sets do
            if f.type.isAppOfArity ``Heap.From 3 && f.type.getArg! 2 == x then
              let T := f.type.getArg! 1
              if T.isConstOf ``Locs.none || (T != x && apart fs T y (fuel - 1)) then return true
  for (x, y) in [(a, b), (b, a)] do
    if x.isAppOfArity ``Locs.one 1 then
      for (G, c) in fs.mems do
        if c == x.appArg! && G != y && apart fs G y (min (fuel - 1) 2) then return true
  return false
where go (a : Lean.Expr) : Nat → List Lean.Expr
  | 0 => [a]
  | k + 1 => a :: (if a.isAppOfArity ``Locs.Part 3 then go (a.getArg! 0) k else [])

/-- What the program has where the model has a value: its type, how to get it, and what it was before if that is known. -/
private structure Slot where
  nm : String := ""
  was : Option Lean.Expr
  ty : Lean.Expr
  now : Lean.Expr

/-- `found1` and `found` are names of one variable. -/
private def baseName (s : String) : String := (s.dropEndWhile (·.isDigit)).toString
private def score (a b : String) : Nat :=
  -- `q01` is a later `q0`
  let later (x y : String) := x.startsWith y && (x.drop y.length).all (·.isDigit)
  if a.isEmpty || b.isEmpty || a.startsWith "__" then 0 else if a == b then 3 else if later a b || later b a then 2
  else if baseName a == baseName b then 1 else 0
private def nameStr (n : Name) : String := match n.eraseMacroScopes with | .str _ s => s | _ => ""

/-- The names in the pattern of `fun (a, b, c) => ..`. -/
private partial def patNames (f : Lean.Expr) : MetaM (List String) := do
  match f.consumeMData with
  | .lam n _ b _ =>
    let b := b.consumeMData
    if let .const (.str _ "uncurry") _ := b.getAppFn then
      if b.getAppNumArgs > 3 then return ← patNames (b.getArg! 3)
    let some i ← isMatcherApp' b | return [nameStr n]
    let idx0 := i.numParams + 1 + i.numDiscrs
    if i.altNumParams.size == 0 || b.getAppNumArgs ≤ idx0 then return [nameStr n]
    let x := b.getArg! idx0
    let rec go (e : Lean.Expr) (k : Nat) : List String := match k, e.consumeMData with
      | k + 1, .lam n _ b _ => nameStr n :: go b k
      | _, _ => []
    let ns := go x (i.altNumParams[0]!)
    -- a value that may also be an early return
    if i.numAlts == 2 && i.altNumParams.size > 1 && b.getAppNumArgs > idx0 + 1
        && b.getArg! (i.numParams + 1) == .bvar 0 && f.consumeMData.bindingDomain!.getAppFn.isConstOf ``Sum then
      return go (b.getArg! (idx0 + 1)) (i.altNumParams[1]!)
    return if i.numAlts == 1 && b.getArg! (i.numParams + 1) == .bvar 0 then ns else [nameStr n]
  | f =>
    if let .const (.str _ "uncurry") _ := f.getAppFn then
      if f.getAppNumArgs > 3 then
        if let .lam n _ b _ := (f.getArg! 3).consumeMData then
          return nameStr n :: (← patNames b)
    return []
where isMatcherApp' (b : Lean.Expr) : MetaM (Option MatcherInfo) := do
  let .const c _ := b.getAppFn | return none
  let some i ← getMatcherInfo? c | return none
  return if b.getAppNumArgs == i.arity then some i else none

/-- How `e` is taken from the tuple `t`: `1` and `2` for its halves. -/
private partial def pathOf (t e : Lean.Expr) : Option String :=
  let e := e.consumeMData
  if e == t then some ""
  else if e.isAppOfArity ``Prod.fst 3 then (pathOf t e.appArg!).map (· ++ "1")
  else if e.isAppOfArity ``Prod.snd 3 then (pathOf t e.appArg!).map (· ++ "2")
  else match e with
    | .proj ``Prod 0 e => (pathOf t e).map (· ++ "1")
    | .proj ``Prod 1 e => (pathOf t e).map (· ++ "2")
    | _ => none

/-- The names that the body of a loop gives to the parts of its state `t`. -/
private partial def letNames (t e : Lean.Expr) : List (String × String) :=
  match e.consumeMData.headBeta with
  | .letE n _ v b _ =>
    match pathOf t v with
    | some p => (p, nameStr n) :: letNames t (b.instantiate1 v)
    | none => []
  | _ => []

private partial def slotsOf (ty e : Lean.Expr) : MetaM (List Slot) := do
  let ty' ← whnfR ty
  if ty'.isAppOfArity ``Prod 2 then
    return (← slotsOf (ty'.getArg! 0) (← mkAppM ``Prod.fst #[e])) ++ (← slotsOf (ty'.getArg! 1) (← mkAppM ``Prod.snd #[e]))
  return [{ was := none, ty, now := e }]

private def repOf? (α : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let β ← mkFreshExprMVar (mkSort 1)
  let some i ← synthInstance? (mkApp2 (mkConst ``Rep) α β) | return none
  let i ← instantiateMVars i
  let t ← whnfR (← inferType i)
  unless t.isAppOfArity ``Rep 2 do return none
  return some (i, t.getArg! 1)

/-- `o`, the type of a place of the program, may be that of an object `α` of the model. -/
private def sameObj (α o : Lean.Expr) : Bool :=
  let o := o.consumeMData
  if o.isAppOfArity ``Obj 1 then
    match α.getAppFn.constName?, o.appArg!.getAppFn.constName? with
    | some a, some b => nameStr a == nameStr b
    | _, _ => true
  else true

/-- The cells that the result of the function may share. -/
private def resultSet : MetaM Lean.Expr := do
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity `PionLean.Sem.FinalQ 3 then
      let q := t.getArg! 2
      let ls ← q.getAppArgs.filterM fun a => return (← inferType a).isConstOf ``Locs
      if let some T := ls[1]? then return T
  return mkConst ``Locs.none

/-- What a loop or a meeting of branches keeps, from the value `s0` of the model and what the program has there:
`fun s t H => ..`. -/
private def mkInv (H s0 τ : Lean.Expr) (t0 : Option Lean.Expr) (sn : List String) (tn : List (String × String)) : TacticM Lean.Expr := do
  let tgt ← instantiateMVars (← getMainTarget)
  let σ ← inferType s0
  let fs ← facts H
  let weak := prefine.weak.get (← getOptions)
  let base (F : Lean.Expr) : Lean.Expr := Id.run do
    let mut b := F
    while b.isAppOfArity ``Locs.Part 3 do b := b.getArg! 0
    return b
  let src (F : Lean.Expr) : Option Lean.Expr :=
    (fs.sets.find? fun f => f.type.isAppOfArity ``Heap.From 3 && f.type.getArg! 0 == fs.H0 && f.type.getArg! 2 == base F).map (·.type.getArg! 1)
  let rec orParts (T : Lean.Expr) : Nat → List Lean.Expr
    | 0 => [T]
    | k + 1 => if T.isAppOfArity ``Locs.or 2 then orParts (T.getArg! 0) k ++ orParts (T.getArg! 1) k else [T]
  let Ss := orParts fs.S 40
  let inS (F : Lean.Expr) : Bool :=
    Ss.contains (base F) || match src F with | some T => T.isConstOf ``Locs.none || (orParts T 40).all fun x => Ss.contains (base x) | none => false
  -- as `inS`, also through several calls and for an object put together from parts
  let rec within (F : Lean.Expr) : Nat → Bool
    | 0 => false
    | k + 1 =>
      if F.isAppOfArity ``Locs.or 2 then within (F.getArg! 0) k && within (F.getArg! 1) k
      else inS F || (match src F with | some T => within T k | none => false)
        || (F.isAppOfArity ``Locs.one 1 && fs.mems.any fun (G, c) => c == F.appArg! && G != F && within G k)
  withLocalDeclD `s σ fun s => withLocalDeclD `t τ fun t => withLocalDeclD `H (mkConst ``Heap) fun H' => do
    let ss ← comps s0 s
    let ts ← match t0 with
      | some t0 => (← comps t0 t).mapM fun (e, p) => return ({ was := some e, ty := ← inferType e, now := p } : Slot)
      | none => slotsOf τ t
    let sn := if sn.length == ss.length then sn else ss.map fun _ => ""
    let mut left := ts.map fun o => { o with nm := ((pathOf t o.now).bind fun p => tn.lookup p).getD "" }
    let addrName (y : Lean.Expr) : MetaM String := do
      if y.isFVar then return nameStr (← y.fvarId!.getUserName) else return ""
    -- the best of `xs` by name; one that another variable of the model is named like is no candidate
    let pick {γ : Type} (n : String) (xs : List (String × γ)) : Option γ := Id.run do
      for k in [3, 2, 1] do
        if let some x := xs.find? fun x => score n x.1 == k then return some x.2
      match xs.find? fun x => sn.all fun m => score m x.1 == 0 with
      | some x => return some x.2
      | none => return (xs.head?).map (·.2)
    let mut eqs : Array Lean.Expr := #[← mkAppM ``Heap.To #[fs.S, fs.H0, H']]
    -- objects: the set before, if any, and what is said of the new one
    let mut ents : Array (Option Lean.Expr × (Lean.Expr → Lean.Expr)) := #[]
    let mut kept : Array Lean.Expr := #[]
    let mut sets : Array Lean.Expr := #[]
    let mut used : Array FVarId := #[]
    let rd (a b : Lean.Expr) : MetaM Bool := withReducible <| isDefEq a b
    let mut placed : Array Lean.Expr := #[]
    for ((e, p), n) in ss.zip sn do
      let ty ← inferType e
      if (← isPlain ty) || (← isOptP ty) then
        let mut cs := []
        for o in left do
          if ← rd o.ty ty then
            match o.was with
            | some e' => if score n o.nm > 0 || (← isDefEq e e') then cs := cs ++ [(o.nm, o.now)]
            | none => cs := cs ++ [(o.nm, o.now)]
        if let some p' := pick n cs then
          left := left.filter (·.now != p')
          eqs := eqs.push (← mkEq p' p)
      else
        let mut rs := []
        for d in fs.reps do
          if !used.contains d.fvarId then
            if ← rd (d.type.getArg! 2) ty then
              if ← rd (d.type.getArg! 5) e then rs := rs ++ [(← addrName (d.type.getArg! 6), d)]
        let r? := pick n rs
        if let some d := r? then
          used := used.push d.fvarId
          let a := d.type.getAppArgs
          let mut o? := left.find? fun o => o.was == some a[6]!
          if o?.isNone then
            let mut os := []
            for o in left do
              if o.was.isNone && sameObj ty o.ty then
                if ← rd o.ty a[3]! then os := os ++ [(o.nm, o)]
            o? := pick n os
          let y := (o?.map (·.now)).getD a[6]!
          if let some o := o? then left := left.filter (·.now != o.now)
          let flat ← flatArr a[2]!
          let a := (a.set! 0 H').set! 5 p |>.set! 6 y
          if flat && o?.isNone then
            kept := kept.push (mkAppN d.type.getAppFn a); sets := sets.push a[1]!
          else ents := ents.push (some a[1]!, fun F => mkAppN d.type.getAppFn (a.set! 1 F))
        else if let some (i, β) ← repOf? ty then
          let mut os := []
          for o in left do
            if sameObj ty o.ty then if ← rd o.ty β then os := os ++ [(o.nm, o)]
          let o? := pick n os
          if let some o := o? then
            left := left.filter (·.now != o.now)
            ents := ents.push (none, fun F => mkAppN (mkConst ``Heap.rep) #[H', F, ty, β, i, p, o.now])
          else
            -- a branch changes it where it is
            let mut hs := []
            for d in fs.reps do
              if !used.contains d.fvarId then
                if ← rd (d.type.getArg! 2) ty then
                  unless ← ss.anyM fun (e, _) => rd (d.type.getArg! 5) e do hs := hs ++ [(← addrName (d.type.getArg! 6), d)]
            if let some d := pick n hs then
              used := used.push d.fvarId
              let a := d.type.getAppArgs
              placed := placed.push a[6]!
              if ← flatArr ty then
                kept := kept.push (mkAppN d.type.getAppFn ((a.set! 0 H').set! 5 p)); sets := sets.push a[1]!
              else ents := ents.push (some a[1]!, fun F => mkAppN d.type.getAppFn ((a.set! 0 H').set! 5 p |>.set! 1 F))
    let placed' := placed
    let moves (c : Lean.Expr) : Bool :=
      placed'.contains c || ss.any fun (e, _) => fs.reps.any fun r => r.type.getArg! 5 == e && r.type.getArg! 6 == c
    -- cells of an object that changes
    let gone := ents.toList.filterMap (·.1)
    let inside (F : Lean.Expr) : Bool := Id.run do
      let mut b := F
      while b.isAppOfArity ``Locs.Part 3 do
        b := b.getArg! 0
        if gone.contains b then return true
      return false
    -- what goes on after a meeting of branches, on both sides
    let next : Option (Lean.Expr × Lean.Expr) := if t0.isSome || !tgt.isAppOfArity ``Refines 8 then none else
      match mbind? (tgt.getArg! 5), (tgt.getArg! 6).consumeMData with
      | some (_, f), .letE _ _ J _ _ => some (f, J)
      | some (_, f), m => (bind? m).map fun (_, g) => (f, g)
      | _, _ => none
    for d in fs.reps do
      if used.contains d.fvarId then continue
      let a := d.type.getAppArgs  -- H F α β inst x y
      let y := a[6]!
      -- an object that became a part of the value, and that nothing uses on its own any more
      if let some (f, g) := next then
        let x := a[5]!
        if x.isFVar && ss.any (fun (e, _) => e != x && (e.find? (· == x)).isSome) && (f.find? (· == x)).isNone && (g.find? (· == y)).isNone then
          if ← ss.anyM fun (e, _) => return (e.find? (· == x)).isSome && !(← isPlain (← inferType e)) then continue
      -- the parts of an object: it has them, and this may change them
      if ← isPart y then
        let c := if y.isProj then y.projExpr! else y.appArg!
        if ← fs.cells.anyM fun d => do
          let b := d.type.getAppArgs
          return b.back! == c && moves b[3]! then continue
        -- a field that the object had before another value was written to it, and that nothing uses any more
        let holds := fs.cells.any fun d =>
          let b := d.type.getAppArgs.back!
          b == c || (b.find? (· == y)).isSome
        unless holds do
          if (tgt.find? (· == y)).isNone then continue
      if ← fs.cells.anyM fun d => do
        let b := d.type.getAppArgs
        return moves b[3]! && (← getEnv).isConstructor (b.back!.getAppFn.constName?.getD .anonymous) && b.back!.getAppArgs.contains y then continue
      let maybe := inS a[1]! || (weak && (match src a[1]! with | some T => (orParts T 16).any inS | none => false))
      if ents.any fun e => match e.1 with | some A => maybe && !apart fs A a[1]! | none => false then continue
      if moves y || inside a[1]! then continue
      match left.find? fun o => o.was == some y with
      | some o => ents := ents.push (some a[1]!, fun F => mkAppN d.type.getAppFn (((a.set! 0 H').set! 6 o.now).set! 1 F))
      | none => kept := kept.push (mkAppN d.type.getAppFn (a.set! 0 H')); sets := sets.push a[1]!
    for d in fs.cells do
      let a := d.type.getAppArgs
      unless moves a[3]! do
        kept := kept.push (mkAppN d.type.getAppFn (a.set! 0 H')); sets := sets.push (mkApp (mkConst ``Locs.one) a[3]!)
    for d in fs.hass do kept := kept.push (mkAppN d.type.getAppFn (d.type.getAppArgs.set! 0 H'))
    -- where an object is from: a call that takes several may share cells of one with another, so then all of them count
    let old (F : Lean.Expr) : Bool := match src F with | some T => !T.isConstOf ``Locs.none | none => true
    let many := (ents.filter fun e => match e.1 with | some F => within F 40 | none => false).size > 1
      && ents.any fun e => match e.1 with | some F => within F 40 && old F | none => false
    let origin (F : Lean.Expr) : MetaM Lean.Expr := do
      if many && within F 40 then return fs.S
      return if base F == F then F else (src F).getD F
    let decls := ents.map fun _ => (`F, fun (_ : Array Lean.Expr) => pure (mkConst ``Locs))
    let body ← withLocalDeclsD decls fun Fs => do
      let new (e : Lean.Expr) : Lean.Expr := e.replace fun x => Id.run do
        for i in [0:ents.size] do
          if ents[i]!.1 == some x then return some Fs[i]!
        return none
      let mut ps := (ents.zip Fs).map fun (e, F) => e.2 F
      ps := ps ++ eqs ++ kept
      for f in fs.sets do
        if !f.type.isAppOfArity ``Heap.From 3 then continue
        if ents.any fun e => match e.1 with | some F => f.type.getAppArgs.contains F && !(many && within F 40) | none => false then
          ps := ps.push (mkAppN f.type.getAppFn (f.type.getAppArgs.map new))
      for i in [0:ents.size] do
        let some A := ents[i]!.1 | continue
        for j in [i + 1:ents.size] do
          if let some B := ents[j]!.1 then
            if apart fs A B then ps := ps.push (← mkAppM ``Locs.Disj #[Fs[i]!, Fs[j]!])
        -- an object that is open has more cells than those of its parts
        for G in (sets ++ sets.map base).toList.eraseDups do
          if apart fs A G then ps := ps.push (← mkAppM ``Locs.Disj #[Fs[i]!, G])
      for i in [0:ents.size] do
        match ents[i]!.1 with
        | some F =>
          if (many && within F 40) || !fs.sets.any (fun f => f.type.isAppOfArity ``Heap.From 3 && f.type.getArg! 2 == F) then
            ps := ps.push (← mkAppM ``Heap.From #[fs.H0, ← origin F, Fs[i]!])
        | none =>
          let from_ ← if weak then resultSet else pure (mkConst ``Locs.none)
          ps := ps.push (← mkAppM ``Heap.From #[fs.H0, from_, Fs[i]!])
          for j in [0:ents.size] do
            if j < i || (j > i && ents[j]!.1.isSome) then ps := ps.push (← mkAppM ``Locs.Disj #[Fs[i]!, Fs[j]!])
          for G in sets.toList.eraseDups do
            if from_.isConstOf ``Locs.none || apart fs from_ G then ps := ps.push (← mkAppM ``Locs.Disj #[Fs[i]!, G])
      let mut b := mkAndN ps.toList
      for F in Fs.reverse do b ← mkAppM ``Exists #[← mkLambdaFVars #[F] b]
      return b
    mkLambdaFVars #[s, t, H'] body

private def withGoalTac (g : MVarId) (t : TacticM Unit) : TacticM (List MVarId) := do
  let gs ← getGoals
  setGoals [g]; t
  let r ← getGoals
  setGoals gs; return r

private def viaT (t : TSyntax `tactic) : TacticM Unit := do
  let s ← saveState
  let slow := prefine.slow.get (← getOptions); let t0 ← IO.monoMsNow
  if slow then
    let x ← PrettyPrinter.ppTactic ⟨t.raw⟩
    IO.eprintln s!"    > {(x.pretty.take 100).toString.replace "\n" " "}"
  tryCatchRuntimeEx (do evalTactic t; if slow then IO.eprintln s!"    < {(← IO.monoMsNow) - t0}ms, {(← getGoals).length} goals") fun e => do
    if slow then IO.eprintln s!"    < error {(← IO.monoMsNow) - t0}ms {((← e.toMessageData.toString).take 700).toString.replace "\n" " "}"
    if e.isRuntime then
      s.restore
      throwError "{e.toMessageData}\nin {t}\nat {← getMainGoal}"
    if ((← e.toMessageData.toString).splitOn "\nin (").length > 1 then throw e
    throwError "{e.toMessageData}\nin ({t})"

/-- The value of the statement `H.rep F x y` has no cells, by its type. -/
private def hasNoLocs (t : Lean.Expr) : MetaM Bool := do
  unless t.isAppOfArity ``Heap.rep 7 do return false
  let c := mkAppN (mkConst ``NoLocs) #[t.getArg! 2, t.getArg! 3, t.getArg! 4]
  return (← synthInstance? c).isSome

/-- Takes conjunctions, tuples and equations of the hypotheses `work` apart. -/
private partial def tidy (g : MVarId) (work : List Name) : MetaM (List MVarId) := do
  match work with
  | [] => return [g]
  | n :: rest => g.withContext do
    let some d := (← getLCtx).findFromUserName? n | tidy g rest
    let t ← whnfR (← instantiateMVars d.type)
    let split (g : MVarId) (f : FVarId) : MetaM (List MVarId) := do
      let mut out := []
      for s in ← g.cases f do
        let (names, g') ← s.mvarId.withContext do
          let mut lctx ← getLCtx
          let mut names := []
          for x in s.fields do
            if let .fvar y := x then
              let n ← mkFreshUserName `x
              lctx := lctx.setUserName y n; names := names ++ [n]
          let g' ← mkFreshExprMVarAt lctx (← getLocalInstances) (← s.mvarId.getType) .syntheticOpaque
          s.mvarId.assign g'
          return (names, g'.mvarId!)
        out := out ++ (← tidy g' (names ++ rest))
      return out
    if t.isAppOf ``And || t.isAppOf ``Exists || t.isAppOf ``Prod || t.isConstOf ``False || t.isConstOf ``Unit
        || t.isConstOf ``PUnit then split g d.fvarId
    else if t.isAppOfArity ``Eq 3 then
      let l ← whnfR (t.getArg! 1); let r ← whnfR (t.getArg! 2)
      if (l.isFVar || r.isFVar) && !((t.getArg! 1).isFVar || (t.getArg! 2).isFVar) then
        let g' ← g.replaceLocalDeclDefEq d.fvarId (← mkEq l r)
        return ← tidy g' (n :: rest)
      if (t.getArg! 1).isFVar || (t.getArg! 2).isFVar then
        try
          let g' ← subst g d.fvarId
          tidy g' rest
        catch _ => tidy g rest
      else if (t.getArg! 1).isAppOf ``Prod.mk && (t.getArg! 2).isAppOf ``Prod.mk || (← whnfR (t.getArg! 1)).isAppOf ``Option.some then
        try split g d.fvarId catch _ => tidy g rest
      else tidy g rest
    else if t.isAppOf ``LoopI then
      let t' ← whnfCore ((← delta? t).getD t).headBeta
      let g' ← g.replaceLocalDeclDefEq d.fvarId (← reduceAll' t')
      tidy g' (n :: rest)
    else if t.isAppOfArity ``LoopQ 9 then
      let a ← whnfR (t.getArg! 6); let b ← whnfR (t.getArg! 7)
      if a.isFVar then
        tidyVar g a.fvarId! n rest
      else if b.isFVar then tidyVar g b.fvarId! n rest
      else if b.isAppOfArity ``Prod.mk 4 && (b.getArg! 2).isFVar then tidyVar g (b.getArg! 2).fvarId! n rest
      else
        let t' ← whnfR ((← unfoldDefinition? t).getD t)
        let t' ← match ← reduceMatcher? t'.headBeta with | .reduced e => pure e | _ => whnfCore t'
        let g' ← g.replaceLocalDeclDefEq d.fvarId t'.headBeta
        tidy g' (n :: rest)
    else if t.isAppOfArity ``Heap.rep 7 then
      let α ← whnfR (t.getArg! 2)
      if α.isAppOf ``Prod then
        let (_, g') ← g.note n (← mkAppM ``rep_pair_fwd #[.fvar d.fvarId])
        tidy (← g'.tryClear d.fvarId) (n :: rest)
      else if α.isConstOf ``String then
        let (_, g') ← g.note n (← mkAppM ``str_rep #[.fvar d.fvarId])
        tidy (← g'.tryClear d.fvarId) (n :: rest)
      else if ← (do if α.isAppOfArity ``Pion.ImmArray 1 then isPlain (α.getArg! 0) else return isImm α) then
        let e ← mkAppM (if α.isAppOf ``Pion.ImmArray then ``immOf else ``immOfB) #[.fvar d.fvarId]
        let some T ← unfoldDefinition? (← inferType e) | tidy g rest
        let (_, g') ← g.note n e T
        tidy (← g'.tryClear d.fvarId) (n :: rest)
      else if (← isPlain α) || (← isOptP α) then
        let (_, g') ← g.note n (← mkAppM (if ← isPlain α then ``rep_plain else ``rep_optP) #[.fvar d.fvarId])
        tidy (← g'.tryClear d.fvarId) (n :: rest)
      else if !(t.getArg! 1).isConstOf ``Locs.none && !(← whnfR (t.getArg! 3)).isConstOf ``Addr && (← hasNoLocs t) then
        let (_, g') ← g.note n (← mkAppM ``rep_nl #[.fvar d.fvarId])
        tidy (← g'.tryClear d.fvarId) (n :: rest)
      else
        let env ← getEnv
        let x ← whnfR (t.getArg! 5); let y ← whnfR (t.getArg! 6)
        if (t.getArg! 5).isAppOf ``Prod.fst || (t.getArg! 5).isAppOf ``Prod.snd || (t.getArg! 6).isAppOf ``Prod.fst || (t.getArg! 6).isAppOf ``Prod.snd then
          if x != t.getArg! 5 || y != t.getArg! 6 then
            let g' ← g.replaceLocalDeclDefEq d.fvarId (mkAppN t.getAppFn ((t.getAppArgs.set! 5 x).set! 6 y))
            return ← tidy g' (n :: rest)
        let β ← whnfR (t.getArg! 3)
        let .const bn _ := β.getAppFn | tidy g rest
        if bn == ``Addr then
          let α ← whnfR (t.getArg! 2)
          unless isArr α do return ← tidy g rest
          let m ← mkAppM (if α.isAppOf ``Pion.Array then ``rep_mem else if α.isAppOf ``Pion.FixedArray then ``rep_memF else if α.isAppOf ``Pion.Map then ``rep_memM else ``rep_memB)
              #[.fvar d.fvarId]
            <|> -- another `Rep` of such a type says it first too
              mkAppM ``And.left #[← mkAppM ``Heap.rep.rel #[.fvar d.fvarId]]
          let mt ← inferType m
          for d in ← getLCtx do if d.type == mt then return ← tidy g rest
          let (_, g') ← g.note (← mkFreshUserName `hm) m mt
          return ← tidy g' rest
        let ctor (e : Lean.Expr) : Option Name := match e.getAppFn with
          | .const c _ => if env.isConstructor c then some c else none
          | _ => none
        match ctor x, ctor y with
        | some cx, some cy =>
          if caseName cy != caseName cx then
            let g ← g.exfalso
            g.assign (← mkAppM ``Heap.rep.rel #[.fvar d.fvarId])
            return ← tidy' rest []
          let inv := if cy == ``Sum.inl then ``rep_ok else if cy == ``Sum.inr then ``rep_err else if cy == ``Option.some then ``rep_some else if cy == ``Option.none then ``True.intro else cy ++ `inv
          if inv == ``True.intro then return ← tidy (← g.tryClear d.fvarId) rest
          unless env.contains inv do return ← tidy g rest
          let (_, g') ← g.note n (← mkAppM inv #[.fvar d.fvarId])
          tidy (← g'.tryClear d.fvarId) (n :: rest)
        | some _, none => if y.isFVar then tidyVar g y.fvarId! n rest else tidy g rest
        | none, some _ => if x.isFVar then tidyVar g x.fvarId! n rest else tidy g rest
        | none, none =>
          if isStructure env bn && y.isFVar then return ← tidyVar g y.fvarId! n rest
          -- which case each side is may be known by an equation
          let known (e : Lean.Expr) : MetaM (Option FVarId) := do
            for h in ← getLCtx do
              if h.isImplementationDetail then continue
              let some (_, a, b) := (← instantiateMVars h.type).consumeMData.eq? | continue
              if (ctor b).isSome && (a == e || (← withReducible (isDefEq a e))) then return some h.fvarId
            return none
          let some ex ← known (t.getArg! 5) | tidy g rest
          let some ey ← known (t.getArg! 6) | tidy g rest
          let (_, g') ← g.note n (← mkAppM ``rep_eqs #[.fvar d.fvarId, .fvar ex, .fvar ey])
          tidy (← g'.tryClear d.fvarId) (n :: rest)
    else tidy g rest
where
  tidy' (_ : List Name) (r : List MVarId) : MetaM (List MVarId) := return r
  reduceAll' (t : Lean.Expr) : MetaM Lean.Expr := return t.headBeta
  tidyVar (g : MVarId) (f : FVarId) (n : Name) (rest : List Name) : MetaM (List MVarId) := do
    let mut out := []
    for s in ← g.cases f do
      out := out ++ (← tidy s.mvarId (n :: rest))
    return out

private partial def introAll (g : MVarId) (acc : List Name := []) : MetaM (MVarId × List Name) := do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData.headBeta
  if t.isForall then
    let n ← mkFreshUserName `x
    let (_, g') ← g.intro n
    introAll g' (acc ++ [n])
  else
    return (← if t == (← g.getType) then pure g else g.replaceTargetDefEq t, acc)

elab "pintros" : tactic => do
  let (g, ns) ← introAll (← getMainGoal)
  replaceMainGoal (← tidy g ns)

/-- `tidy` for everything known of objects, and for what is known of a part of a value that has just been taken
apart: `(a, b).1 = c` says what the variable `a` is. -/
private def tidyReps (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let mut ns := []
  for d in ← getLCtx do
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``Heap.rep 7 then ns := ns ++ [d.userName]
    else if let some (_, a, b) := t.eq? then
      if ← [a, b].anyM fun x => return !x.isFVar && (← whnfR x).isFVar then ns := ns ++ [d.userName]
  tidy g ns

private def refNames (m : Lean.Expr) : Option Name :=
  match m.getAppFn with
  | .const n _ => some (n ++ `ref)
  | _ => none

/-- Finds the refinement theorem for the call `m`, or a hypothesis that says the same. -/
private def callLemma (m : Lean.Expr) : TacticM (Option (TSyntax `term)) := do
  let some n := refNames m | return none
  if (← getEnv).contains n then return some (mkIdent n)
  -- a function of the group of mutually recursive ones at hand
  let n := n.getPrefix ++ `rref
  if (← getEnv).contains n then return some (mkIdent n) else return none

/-- The parts of `Ok S T H` that the theorem ends in, kept in the context by `prefine`. -/
def FinalQ {α β : Type} (_ : α → β → Heap → Prop) : Prop := True

/-- `Q'` for what is after `x` in `x >>= f`, from the state in one of the branches. -/
private partial def branchState (r : Lean.Expr) : MetaM (Option Lean.Expr) := do
  -- last value returned by a branch of the model whose parts are known in the context
  let r ← headM r
  if r.isAppOfArity ``Aeneas.Std.Result.ok 2 then return some (r.getArg! 1)
  if r.isAppOfArity ``ite 5 then
    let a ← branchState (r.getArg! 4)
    let b ← branchState (r.getArg! 3)
    let ok (x : Option Lean.Expr) := x.any fun x => !x.hasLooseBVars && !x.isAppOf ``Sum.inl
    if ok a then return a
    if ok b then return b
    if a.any (!·.hasLooseBVars) then return a
    return b
  if let some m ← matchMatcherApp? r then
    let mut best := none
    for x in m.alts do
      let mut b := x.getForallBody.consumeMData
      while b.isLambda do b := b.bindingBody!.consumeMData
      if let some v ← branchState'' b 16 then
        if !v.isAppOf ``Sum.inl then return some v else best := some v
    return best
  if let some (_, .lam _ _ b _) := mbind? r then
    if let some x ← branchState'' b 16 then return some x
  return none
where
  branchState'' (b : Lean.Expr) (fuel : Nat) : MetaM (Option Lean.Expr) := do
    if fuel == 0 then return none
    let b := b.consumeMData.headBeta
    if let some v ← branchState' b then return some v
    if b.isAppOfArity ``ite 5 then
      let a ← branchState'' (b.getArg! 4) (fuel - 1)
      let c ← branchState'' (b.getArg! 3) (fuel - 1)
      let ok (x : Option Lean.Expr) := x.any fun x => !x.hasLooseBVars && !x.isAppOf ``Sum.inl
      if ok a then return a
      if ok c then return c
      return a <|> c
    if let .letE _ _ v body _ := b then
      return ← branchState'' (body.instantiate1 v) (fuel - 1)
    if let some m ← matchMatcherApp? b then
      let mut best := none
      for x in m.alts do
        let mut c := x.getForallBody.consumeMData
        while c.isLambda do c := c.bindingBody!.consumeMData
        if let some v ← branchState'' c (fuel - 1) then
          if !v.isAppOf ``Sum.inl then return some v else best := some v
      return best
    if let some (_, .lam _ _ c _) := mbind? b then return ← branchState'' c (fuel - 1)
    return none
  branchState' (b : Lean.Expr) : MetaM (Option Lean.Expr) := do
    if b.isAppOfArity ``Aeneas.Std.Result.ok 2 && !(b.getArg! 1).hasLooseBVars then return some (b.getArg! 1)
    return none

private def finalQ : MetaM Lean.Expr := do
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``FinalQ 3 then return t.getArg! 2
  throwError "prefine: no `FinalQ`"

/-- Opens the object whose cell is read. -/
elab "pobj_load" : tactic => do
  (← getMainGoal).withContext do
  let G ← getR (← getMainGoal)
  let some (x, _) := bind? G.m | throwError "no read"
  unless x.getAppNumArgs > 2 do throwError "no read"
  let a := x.getArg! 2
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Heap.rep 7 && t.getArg! 0 == G.H && t.getArg! 6 == a then
      let h := mkIdent `hobj
      let e ← Term.exprToSyntax (.fvar d.fvarId)
      evalTactic (← `(tactic| (have $h := $e; pobj_open $h)))
      replaceMainGoal (← tidy (← getMainGoal) [`hobj])
      return
  throwError "no object"

/-- Looks at the variable behind `d`: replaces it by the constructor it is known to be, or tells the cases apart. -/
private partial def splitOnVar (d : Lean.Expr) : TacticM Bool := do
  let mut v ← whnfR d
  -- a pattern may look at the parts of a constructor
  if let .const c _ := v.getAppFn then
    if (← getEnv).isConstructor c then
      let some x ← part? v | return false
      v := x
  unless v.isFVar do return false
  let g ← getMainGoal
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    if let some (_, a, b) := (← instantiateMVars h.type).eq? then
      if a.isFVar || !(← getEnv).isConstructor (b.getAppFn.constName?.getD .anonymous) then continue
      if (← whnfR a) == v && !b.containsFVar v.fvarId! then
        let g ← g.changeLocalDecl h.fvarId (← mkEq v b)
        let g ← subst g v.fvarId!
        replaceMainGoal (← tidyReps g)
        return true
  let mut out := []
  for s in ← g.cases v.fvarId! do out := out ++ (← tidyReps s.mvarId)
  replaceMainGoal out
  return true
where
  part? (v : Lean.Expr) : MetaM (Option Lean.Expr) := do
    for x in v.getAppArgs do
      let x ← whnfR x
      if x.isFVar then
        let .const n _ := (← whnfR (← inferType x)).getAppFn | continue
        if n.getRoot == `Pt || n == ``Bool || n == ``Option || n == ``Sum || n == ``Prod then
          if (← getEnv).find? n |>.any (·.isInductive) then return some x
      else if (← getEnv).isConstructor (x.getAppFn.constName?.getD .anonymous) then
        if let some y ← part? x then return some y
    return none


/-- Makes the program's operation `x` have the numbers that the operation `rx` of the model has, where the two sides
say one of them in other words. -/
private def alignArgs (g : MVarId) (G : RGoal) (x rx : Lean.Expr) (k : Nat) : TacticM Bool := do
  let xa := x.getAppArgs; let ra := rx.getAppArgs
  if xa.size < k || ra.size < k then return false
  for i in [1:k+1] do
    let a' := xa[xa.size - i]!; let a := ra[ra.size - i]!
    unless ← withReducible (isDefEq (← inferType a') (← inferType a)) do continue
    if a' == a || (← withReducible (isDefEq a' a)) then continue
    let s ← saveState
    let rest := (← getUnsolvedGoals).filter (· != g)
    try
      -- the model first, as everywhere
      let p ← mkFreshExprSyntheticOpaqueMVar (← mkEq a a')
      setGoals [p.mvarId!]
      evalTactic (← `(tactic| peq))
      let p ← mkEqSymm (← instantiateMVars p)
      let xi := xa.size - i
      let f ← withLocalDeclD `z (← inferType a') fun z =>
        let x' := mkAppN x.getAppFn (xa.set! xi z)
        let m' := mkAppN G.m.getAppFn (G.m.getAppArgs.set! 4 x')
        mkLambdaFVars #[z] (mkAppN G.all.getAppFn (G.all.getAppArgs.set! 6 m'))
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkApp f a).headBeta
      g.assign (← mkEqMPR (← mkCongrArg f (← instantiateMVars p)) g')
      setGoals (g'.mvarId! :: rest)
      return true
    catch e =>
      let m ← e.toMessageData.toString
      s.restore
      if prefine.slow.get (← getOptions) then IO.eprintln s!"alignArgs: {m}"
  return false

/-- What holds from where branches meet, where it speaks of one of `ds`. -/
private def joinsOf (g : MVarId) (ds : Array Lean.Expr) : MetaM (Array FVarId) := g.withContext do
  (← getLCtx).foldlM (init := #[]) fun ks h => do
    let t ← instantiateMVars h.type
    return if !h.isImplementationDetail && t.isForall && t.getForallBody.isAppOf ``Refines && (t.find? (ds.contains ·)).isSome then ks.push h.fvarId else ks

/-- Tells the cases of `d` apart, a part of a value of one side. What stands for it on the other side is of the same case. -/
private def splitOther (d : Lean.Expr) : TacticM Bool := do
  if d.isFVar || d.hasLooseBVars then return false
  let g ← getMainGoal
  g.withContext do
  let env ← getEnv
  let isC (e : Lean.Expr) := env.isConstructor (e.getAppFn.constName?.getD .anonymous)
  if isC (← whnfR d) then return false
  let mut best : Option (LocalDecl × Lean.Expr × Nat) := none
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let t := (← instantiateMVars h.type).consumeMData
    let ab? := if let some (_, a, b) := t.eq? then some (a, b) else if t.isAppOfArity ``Heap.rep 7 then some (t.getArg! 5, t.getArg! 6) else none
    let some (a, b) := ab? | continue
    let some e := (if a == d then some b else if b == d then some a else none) | continue
    let k := if isC e then 2 else 1
    if (best.map (·.2.2)).getD 0 < k then best := some (h, e, k)
  let n ← mkFreshUserName `x
  let (g, hs) ← match best with
    | some (h, _, _) => do let (f, g) ← g.note n h.toExpr (← instantiateMVars h.type); pure (g, #[f])
    | none => pure (g, #[])
  let args := match best with
    | some (_, e, k) => if k == 1 && !e.isFVar then #[({ expr := d, hName? := some `hm } : GeneralizeArg), { expr := e, hName? := some `hm }] else #[{ expr := d, hName? := some `hm }]
    | none => #[{ expr := d, hName? := some `hm }]
  -- what holds from where branches meet is said of the same value
  let ks ← joinsOf g (args.map (·.expr))
  let (_, fs, g) ← g.withContext (g.generalizeHyp args (hs ++ ks))
  if let some (_, _, 2) := best then
    replaceMainGoal (← tidy g [n]); return true
  let mut out := []
  for s in ← g.cases fs[0]! do out := out ++ (← if best.isNone then tidyReps s.mvarId else tidy s.mvarId [n])
  replaceMainGoal out
  return true

private def lamNames : Lean.Expr → Nat → List String
  | .lam n _ b _, k + 1 => nameStr n :: lamNames b k
  | .mdata _ e, k => lamNames e k
  | _, _ => []

/-- What follows the value of the model in `r` is what follows a point where branches meet. -/
private def joinsAt (r : Lean.Expr) : TacticM Bool := do
  let some (x, f) := mbind? r | return false
  unless x.getAppNumArgs > 1 do return false
  let v := x.getArg! 1
  let next := (mkApp f v).headBeta
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isForall && t.getForallBody.isAppOfArity ``Refines 8 do continue
    let is ← forallTelescope t fun xs t => do
      if xs.isEmpty || !t.isAppOfArity ``Refines 8 then return false
      let f' := (t.getArg! 5)
      let e := f'.replaceFVar xs[0]! (if v.isAppOfArity ``Sum.inr 3 then v.getArg! 2 else v)
      return e == next || e.headBeta == next
    if is then return true
  return false

/-- `_`, or a tuple of them, so that taking a value of type `t` apart goes on. -/
private partial def holes (t : Lean.Expr) : TacticM (TSyntax `term) := do
  let t ← whnfR t
  if t.isAppOfArity ``Prod 2 then
    let a ← holes (t.getArg! 0); let b ← holes (t.getArg! 1)
    `(term| ($a, $b))
  else `(term| _)

/-- Calls the new cell of the step what the program calls it. -/
private def nameAddr (n : String) (old : LocalContext) : TacticM Unit := do
  if n.isEmpty then return
  let g ← getMainGoal
  let some d := (← g.getDecl).lctx.findDeclRev? fun d =>
    if !d.isImplementationDetail && d.type.isConstOf ``Addr && !old.contains d.fvarId then some d else none | return
  replaceMainGoal [← g.rename d.fvarId (.str .anonymous n)]

/-- Empty arrays of what is not plain among the values `s0` of the model: which cell of the program they are. -/
private def emptyReps (H s0 : Lean.Expr) (sn : List String) : TacticM Bool := do
  let g ← getMainGoal
  g.withContext do
    let ss ← comps s0 s0
    let sn := if sn.length == ss.length then sn else ss.map fun _ => ""
    let fs ← facts H
    for ((e, _), n) in ss.zip sn do
      unless e.isAppOfArity ``Pion.Array.ofList 2 && (e.getArg! 1).isAppOf ``List.nil do continue
      let ty ← whnfR (← inferType e)
      unless ty.isAppOfArity ``Pion.Array 1 do continue
      let α := ty.getArg! 0
      if ← isPlain α then continue
      if ← fs.reps.anyM fun d => withReducible <| isDefEq (d.type.getArg! 5) e then continue
      let mut cs := []
      for d in fs.cells do
        let a := d.type.getAppArgs
        if a.back!.isAppOf ``List.nil && a[3]!.isFVar then cs := cs ++ [(nameStr (← a[3]!.fvarId!.getUserName), d)]
      let best := (cs.filter fun c => score n c.1 > 0) ++ (cs.filter fun c => sn.all fun m => score m c.1 == 0)
      for (_, d) in best do
        let some (i, β) ← repOf? ty | continue
        let s ← saveState
        try
          let h ← mkFreshExprMVar (mkAppN (mkConst ``Heap.rep) #[H, mkApp (mkConst ``Locs.one) d.type.getAppArgs[3]!, ty, β, i, e, d.type.getAppArgs[3]!]) .syntheticOpaque
          setGoals [h.mvarId!]
          evalTactic (← `(tactic| prep))
          let h ← instantiateMVars h
          let (f, g') ← g.note (← mkFreshUserName `x) h (← inferType h)
          setGoals (← tidy (← g'.tryClear d.fvarId) [← g'.withContext f.getUserName])
          return true
        catch _ => s.restore
    return false

/-- Objects of the state `s0` that are open and changed: says of each what it is as a whole. With `lost`, only of those
of whose type nothing in the context is one. -/
private def closeReps (H s0 : Lean.Expr) (lost : Bool := false) : TacticM Bool := do
  let g ← getMainGoal
  g.withContext do
    let fs ← facts H
    for (e, _) in ← comps s0 s0 do
      unless (← getEnv).isConstructor (e.getAppFn.constName?.getD .anonymous) do continue
      if e.hasLooseBVars then continue
      let ty ← inferType e
      if (← isPlain ty) then continue
      let some (i, β) ← repOf? ty | continue
      unless (← whnfR β).isConstOf ``Addr do continue
      if ← fs.reps.anyM fun d => withReducible <| isDefEq (d.type.getArg! 5) e then continue
      if lost && (← fs.reps.anyM fun d => withReducible <| isDefEq (d.type.getArg! 2) ty) then continue
      let some T := ty.getAppFn.constName? | continue
      for d in fs.cells do
        let a := d.type.getAppArgs
        unless (a[1]!.getAppFn.constName?.map nameStr) == some (nameStr T) && a[1]!.getAppFn.constName? == some (`Pt ++ T) do continue
        let s ← saveState
        try
          let F ← mkFreshExprMVar (mkConst ``Locs)
          let t := mkAppN (mkConst ``Heap.rep) #[H, F, ty, β, i, e, a[3]!]
          let p ← mkFreshExprMVar t .syntheticOpaque
          setGoals [p.mvarId!]
          evalTactic (← `(tactic| prep))
          let p ← instantiateMVars p
          if p.hasExprMVar then throwError "open"
          let (_, g') ← g.note (← mkFreshUserName `x) p (← instantiateMVars t)
          setGoals [g']
          return true
        catch _ => s.restore
    return false

/-- The value of a shift of the model. -/
def shiftVal? (e : Lean.Expr) : Option Name := match e.getAppFn.constName? with
  | some ``Pion.U64.shr => ``shr64 | some ``Pion.U64.shl => ``shl64
  | some ``Pion.U64.shr_i32 => ``shr64i | some ``Pion.U64.shl_i32 => ``shl64i
  | some ``Pion.I64.shr_i32 => ``sar64i | some ``Pion.I64.shl_i32 => ``sal64i
  | some ``Pion.U32.shr => ``shr32 | some ``Pion.U32.shl => ``shl32
  | some ``Pion.U32.shr_i32 => ``shr32i | some ``Pion.U32.shl_i32 => ``shl32i
  | some ``Pion.I32.shr => ``sar32 | some ``Pion.I32.shl => ``sal32
  | _ => none

/-- The program `m` goes to a point where branches meet: the hypothesis that says what holds from there. -/
private def endPath (r m : Lean.Expr) : TacticM Bool := do
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    unless t.isForall do continue
    let is ← forallTelescope t fun _ t => return t.isAppOfArity ``Refines 8 && (t.getArg! 6).getAppFn == m.getAppFn
    unless is do continue
    let h ← Term.exprToSyntax (.fvar d.fvarId)
    let isOk := (mbind? r).any (·.1.isAppOfArity ``Aeneas.Std.Result.ok 2)
    let v ← match mbind? r with
      | some (x, _) => if x.isAppOfArity ``Aeneas.Std.Result.ok 2 then
          let v := x.getArg! 1
          Term.exprToSyntax (if v.isAppOfArity ``Sum.inr 3 then v.getArg! 2 else v) else holes t.bindingDomain!
      | none => holes t.bindingDomain!
    let bs ← m.getAppArgs.mapM fun b => Term.exprToSyntax b
    if isOk then viaT (← `(tactic| refine Refines.mpure ?_))
    viaT (← `(tactic| (refine $h $v $bs* _ ?_; beta_reduce; pfin)))
    return true
  return false

elab "pstep" : tactic => do
  let g ← redProjAll (← getMainGoal)
  replaceMainGoal [g]
  g.withContext do
  let G ← getR g
  let m ← redProj (← headP G.m)
  if let some (x, _) := bind? m then
    if isPure x then
      replaceMainGoal [← setR g G.all G.r m]
      return ← viaT (← `(tactic| refine Refines.pureB ?_))
  if m.isApp && m.getAppFn.isFVar then
    -- as it is written it still says which value the model has here
    let r0 := G.r.consumeMData.headBeta
    if (← matchMatcherApp? r0).isSome || (mbind? r0).any (·.1.isAppOfArity ``Aeneas.Std.Result.ok 2) then
      let s ← saveState
      try
        replaceMainGoal [← setR g G.all r0 m]
        if ← endPath r0 m then return
      catch e =>
        let w ← e.toMessageData.toString
        if prefine.slow.get (← getOptions) then IO.eprintln s!"endPath: {w}"
      s.restore
  let r ← redProj (← headM G.r)
  let g ← if atIte r then redHead g 5 else pure g
  let g ← if atIte m then redHead g 6 else pure g
  let g ← setR g (← getR g).all r m
  replaceMainGoal [g]
  g.withContext do
  if let some (x, _) := bind? m then
    if let .const n _ := x then
      if (← getEnv).contains (n ++ `eq_pure) then return ← viaT (← `(tactic| refine Refines.constB $(mkIdent (n ++ `eq_pure)) ?_))
  if let .const n _ := m then
    if (← getEnv).contains (n ++ `eq_pure) then return ← viaT (← `(tactic| refine Refines.const $(mkIdent (n ++ `eq_pure)) ?_))
  -- the model first
  if let some h := shiftVal? r then return ← viaT (← `(tactic| refine Refines.val $(mkIdent h) ?_))
  if let some (x, _) := mbind? r then
    if let some h := shiftVal? x then return ← viaT (← `(tactic| refine Refines.valB $(mkIdent h) ?_))
    if let some (x1, _) := mbind? x then
      -- the program is where branches meet; the model may be, too, and be a sequence there
      if m.isApp && m.getAppFn.isFVar && !x1.isAppOfArity ``Aeneas.Std.Result.ok 2 then
        for d in ← getLCtx do
          let t ← instantiateMVars d.type
          unless t.isForall do continue
          let is ← forallTelescope t fun _ t => return t.isAppOfArity ``Refines 8 && (t.getArg! 6).getAppFn == m.getAppFn
          unless is do continue
          let s ← saveState
          try
            let h ← Term.exprToSyntax (.fvar d.fvarId)
            let v ← holes t.bindingDomain!
            let bs ← m.getAppArgs.mapM fun b => Term.exprToSyntax b
            viaT (← `(tactic| (refine $h $v $bs* _ ?_; beta_reduce)))
          catch _ => s.restore; continue
          return ← viaT (← `(tactic| pfin))
      return ← viaT (← `(tactic| refine Refines.massoc ?_))
    -- the length of an immutable array is no step of the program
    if x.isAppOf ``Pion.ImmArray.length then return ← viaT (← `(tactic| first | refine Refines.lenI (by pimm) ?_ | refine Refines.lenIR (by assumption) ?_))
    if x.isAppOf ``Pion.String.length then return ← viaT (← `(tactic| refine Refines.lenS (by pimm) ?_))
    if x.isAppOf ``Pion.ImmBytes.length then return ← viaT (← `(tactic| refine Refines.lenIB (by pimm) ?_))
    if x.isAppOfArity ``Aeneas.Std.Result.ok 2 then
      -- on the way to where branches meet, the value of the model is still needed
      unless !isPure m && (← joinsAt r) do return ← viaT (← `(tactic| refine Refines.mpure ?_))
  -- a point where branches meet
  if let .letE _ Jt J b _ := m then
    -- it only applies a pure wrapper/negation to what the branches give, where the model does so in each: no point of its own
    let neg ← lambdaTelescope J fun xs e => do
      let xsSet : Std.HashSet FVarId := xs.foldl (init := {}) fun s x =>
        if x.isFVar then s.insert x.fvarId! else s
      let usesX (a : Lean.Expr) : Bool := (a.find? fun s => s.isFVar && xsSet.contains s.fvarId!).isSome
      let hasNotOfX (a : Lean.Expr) : Bool :=
        (a.find? fun s => s.isAppOfArity ``not 1 && usesX s).isSome
      let transformsX (a : Lean.Expr) : Bool := usesX a && !xs.contains a
      let isMonadic (a : Lean.Expr) : Bool :=
        (a.find? fun s => s.isAppOf ``Bind.bind || s.isAppOf ``Aeneas.Std.bind || s.isAppOf ``Aeneas.Std.loop).isSome
      let rec peel (t : Lean.Expr) (fuel : Nat) : Lean.Expr × Bool :=
        match fuel with
        | 0 => (t, false)
        | fuel + 1 =>
          let t := t.consumeMData
          if let .letE _ _ v body _ := t then
            if !v.isLambda && !isMonadic v then
              peel (body.instantiate1 v) fuel
            else (t, false)
          else if t.isApp && t.getAppFn.consumeMData.isLambda then
            peel (t.getAppFn.consumeMData.beta t.getAppArgs) fuel
          else if let some (x, f) := bind? t then
            if isPure x then
              let v := x.getArg! 3
              if hasNotOfX v then (t, true)
              else peel (mkApp f v).headBeta fuel
            else (t, false)
          else (t, false)
      let (e', hitNot) := peel e 16
      if hitNot then return true
      -- forwarding a transformed parameter directly to an outer join point or `pure` does not duplicate a join body
      if !xs.isEmpty && e'.getAppFn.isFVar && !xs.contains e'.getAppFn && !isMonadic e' && e'.getAppArgs.any transformsX then
        return true
      if !xs.isEmpty && isPure e' && transformsX (e'.getArg! 3) then
        return true
      -- it asks for the condition that the branches found (unless the model branches on it too)
      if e.isAppOfArity ``ite 5 then
        let c := e.getArg! 1
        if c.isAppOfArity ``Eq 3 && (c.getArg! 1).isFVar then
          if (← inferType (c.getArg! 1)).isConstOf ``Bool then
            let matched := match mbind? r with
              | some (_, .lam _ _ fb _) =>
                let f0 := fb.consumeMData.headBeta
                let lhs := (mbind? f0).elim f0 (·.1)
                lhs.isAppOfArity ``ite 5 && (lhs.getArg! 1).hasLooseBVar 0
              | _ => false
            if !matched then return true
      return e'.getAppFn.isFVar && e'.getAppArgs.any (·.isAppOfArity ``not 1)
    -- the model branches on something else here
    let neg ← if neg then pure true else match mbind? r with
      | some (x, _) => do
        if x.isAppOfArity ``ite 5 && b.isAppOfArity ``ite 5 && !(b.getArg! 1).hasLooseBVars then
          let s ← saveState
          let same ← try
              let p ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Iff #[x.getArg! 1, b.getArg! 1])
              setGoals [p.mvarId!]
              evalTactic (← `(tactic| pcond)); pure true
            catch _ => pure false
          s.restore; pure !same
        else pure false
      | none => pure false
    if neg then
      let g ← setR g G.all r (b.instantiate1 J)
      replaceMainGoal [g]; return
    if let some (x, _) := mbind? r then
      if x.isAppOf ``ite || (← matchMatcherApp? x).isSome then
        if let some v0 ← (do
          match ← branchState x with
          | some v => pure (if v.isAppOf ``Sum.inl then none else some v)
          | none => pure none) then
          -- the program does not come here when it returned: the model's value is the other half
          let early := v0.isAppOfArity ``Sum.inr 3
          let v := if early then v0.getArg! 2 else v0
          let (γs, _) ← forallTelescope Jt fun xs _ => return (← xs.mapM fun x => inferType x, ())
          let τ ← if γs.isEmpty then pure (mkConst ``Unit) else
            γs.toList.dropLast.foldrM (fun a b => mkAppM ``Prod #[a, b]) γs.back!
          if ← emptyReps G.H v (← patNames ((mbind? r).get!).2) then return
          if ← closeReps G.H v (lost := true) then return
          let k := γs.size
          let jn := (List.range k).zip (lamNames J k) |>.map fun (i, n) => ("".pushn '2' i ++ (if i + 1 == k then "" else "1"), n)
          let q ← mkInv G.H v τ none (← patNames ((mbind? r).get!).2) jn
          let some (_, f) := mbind? r | unreachable!
          let P ← withLocalDeclD `k Jt fun k => do
            let gas := G.all.getAppArgs
            let decls := #[(`a, ← inferType v)] ++ γs.map (`b, ·)
            let vf (y : Lean.Expr) : Lean.Expr := if early then mkApp v0.appFn! y else y
            let T ← withLocalDeclsDND decls fun ys => withLocalDeclD `H (mkConst ``Heap) fun H' => do
              let bs := ys.extract 1 ys.size
              let tup ← if bs.isEmpty then pure (mkConst ``Unit.unit) else
                bs.toList.dropLast.foldrM (fun a b => mkAppM ``Prod.mk #[a, b]) bs.back!
              let goal := mkAppN G.all.getAppFn (((gas.set! 4 H').set! 5 (mkApp f (vf ys[0]!)).headBeta).set! 6 (mkAppN k bs))
              mkForallFVars (ys.push H') (← mkArrow (mkAppN q #[ys[0]!, tup, H']).headBeta goal)
            mkLambdaFVars #[k] T
          let P ← Term.exprToSyntax P
          let body ← Term.exprToSyntax (.lam `k Jt b .default)
          let Js ← Term.exprToSyntax J
          viaT (← `(tactic| refine Refines.join (J := $Js) (body := $body) $P (fun k hk => ?_) ?_))
          viaT (← `(tactic| on_goal 2 => pintros))
          return
    let g ← setR g G.all r (b.instantiate1 J)
    replaceMainGoal [g]; return
  -- the model takes apart a pair that it knows by name only
  let e := (mbind? r).elim r (·.1)
  if let .const (.str _ "uncurry") _ := e.getAppFn then
    if e.getAppNumArgs ≥ 5 then
      if ← splitOnVar (e.getArg! 4) then return
  if isPure m then
    if r.isAppOfArity ``Aeneas.Std.Result.ok 2 then
      return ← viaT (← `(tactic| (refine Refines.ret ?_; (try guarded (simp only [LoopI, LoopQ])); pfin)))
    if (mbind? r).any (·.1.isAppOf ``ite) then return ← viaT (← `(tactic| piteL))
    if r.isAppOf ``ite then return ← viaT (← `(tactic| piteL))
    let e := (mbind? r).elim r (·.1)
    if let some a ← matchMatcherApp? e then
      for d in a.discrs do if ← splitOnVar d then return
      for d in a.discrs do if ← splitOther d then return
    throwError "prefine: the program returns, the model goes on; {r.getAppFn} {(← redMatch r).isSome} {(← matchMatcherApp? r).isSome}{indentExpr r}\n{g}"
  let onIte (x : Lean.Expr) (inBind : Bool) : TacticM Unit := do
    let mr := (mbind? r).map (·.1)
    if inBind then
      -- `let x ← if ..; f x`: both have it
      if let some rx := mr then
        if rx.isAppOf ``ite && x.getAppNumArgs > 0 then
          let some v ← branchState rx | throwError "prefine: no state for the branch"
          let _ := x
          let q ← Term.exprToSyntax (← mkInv G.H v (x.getArg! 0) none (← patNames ((mbind? r).get!).2) [])
          viaT (← `(tactic| refine Refines.bind (Q' := $q) ?_ ?_))
          viaT (← `(tactic| on_goal 2 => pintros))
          return
      viaT (← `(tactic| fail "prefine: a branch the model does not have"))
    else if r.isAppOf ``ite then
      viaT (← `(tactic| first | refine Refines.ite (by pcond) (fun hc => ?_) (fun hc => ?_) | piteR))
    else if (mr.map (·.isAppOf ``ite)).getD false then
      viaT (← `(tactic| first | refine Refines.iteB (by pcond) (fun hc => ?_) (fun hc => ?_) | piteR))
    else
      viaT (← `(tactic| piteR))
  if m.isAppOf ``ite then return ← onIte m false
  if m.isAppOf ``panicM then return ← viaT (← `(tactic| exact Refines.panic))
  let onMatch (e : Lean.Expr) : TacticM Unit := do
    let some a ← matchMatcherApp? e | throwError "prefine: cannot step{indentExpr e}"
    let some d := a.discrs.find? (fun d => !(d.isAppOf ``Prod.mk)) <|> a.discrs[0]? | throwError "prefine: match"
    let g ← getMainGoal
    unless ← splitOnVar d do
      if d.isAppOf ``Prod.mk then throwError "prefine: match"
      unless ← splitOther d do
        let (_, fs, g) ← g.generalizeHyp #[{ expr := d, hName? := some `hm }] (← joinsOf g #[d])
        let mut out := []
        for s in ← g.cases fs[0]! do out := out ++ (← tidyReps s.mvarId)
        replaceMainGoal out
  if (← matchMatcherApp? m).isSome then return ← onMatch m
  if let some (x, _) := bind? m then
    if (bind? x).isSome then return ← viaT (← `(tactic| refine Refines.assoc ?_))
    if isPure x then return ← viaT (← `(tactic| refine Refines.pureB ?_))
    if x.isAppOf ``panicM then return ← viaT (← `(tactic| exact Refines.panicB))
    if x.isAppOf ``ite then return ← onIte x true
    if (← matchMatcherApp? x).isSome then
      -- the same value looked at on both sides
      if let some rx := (mbind? r).map (·.1) then
        if (← matchMatcherApp? rx).isSome then return ← onMatch x
      return ← onMatch x
    -- the model decides something the program does not ask for here
    let own := match x.getAppFn.constName? with
      | some c => [``Rt.load, ``Rt.store, ``Rt.alloc, ``Rt.Array.lit, ``Rt.Array.make, ``Rt.Array.copy, ``Rt.Array.push, ``Rt.Array.pop, ``Rt.Bytes.beq, ``Rt.Map.new, ``Rt.Map.get, ``Rt.Map.contains, ``Rt.Map.set].contains c
      | none => false
    let own ← if x.isAppOf ``Rt.Array.push && x.getAppNumArgs > 0 then isPlain (x.getArg! 0) else pure own
    unless own do
      let e := (mbind? r).elim r (·.1)
      if let some a ← matchMatcherApp? e then
        for d in a.discrs do if ← splitOnVar d then return
        for d in a.discrs do if ← splitOther d then return
      if e.isAppOf ``ite then
        if e == r then return ← viaT (← `(tactic| piteL))
        else return ← viaT (← `(tactic| piteL))
    let k := match x.getAppFn.constName? with
      | some c => if [``iDiv, ``iRem, ``uDiv, ``uRem, ``Rt.Bytes.set].contains c then 2 else if [``Rt.Bytes.get, ``Rt.Bytes.new, ``Rt.Array.get, ``Rt.ImmArray.get].contains c then 1
          else if c == ``Rt.Array.set then 2 else 0
      | none => 0
    if k > 0 then
      if let some (rx, _) := mbind? r then
        if let .const (.str (.str (.str .anonymous "Pion") _) op) _ := rx.getAppFn then
          if ["div", "rem", "get", "set", "newChecked"].contains op then
            let G := { G with m := m, r := r, all := mkAppN G.all.getAppFn ((G.all.getAppArgs.set! 5 r).set! 6 m) }
            if ← alignArgs g G x rx k then return
    let elemPlain ← if (`PionLean.Sem.Rt.Array).isPrefixOf (x.getAppFn.constName?.getD .anonymous) && x.getAppNumArgs > 0 then isPlain (x.getArg! 0) else pure true
    let tacs ← match x.getAppFn.constName? with
      | some ``Rt.load => pure (some (← `(tactic| first
          | (refine Refines.load (by assumption) ?_)
          | (pobj_load; refine Refines.load (by assumption) ?_))))
      | some ``Rt.store => pure (some (← `(tactic| (refine Refines.storeT (by assumption) ?_; pintros; heap_step))))
      | some ``Rt.Array.length => pure (some (← `(tactic| ((first | refine Refines.len (by assumption) ?_ | refine Refines.lenF (by assumption) ?_); pintros))))
      | some ``Rt.Array.get => pure (some (← if elemPlain then `(tactic| ((first | refine Refines.atP (by assumption) ?_ | refine Refines.atFP (by assumption) ?_ | refine Refines.atPe (by assumption) (by peq) ?_ | refine Refines.atFPe (by assumption) (by peq) ?_); pintros)) else `(tactic| ((first | refine Refines.at_ (by assumption) ?_ | refine Refines.atF (by assumption) ?_); pintros))))
      | some ``Rt.Array.set => pure (some (← if elemPlain then `(tactic| ((first | refine Refines.setP (by assumption) ?_ | refine Refines.setFP (by assumption) ?_); pintros; heap_step))
          else `(tactic| (refine Refines.set_ (by assumption) (by prep) (by heap_notin) ?_; pintros; heap_step))))
      | some ``Rt.Array.push =>
          if x.getAppNumArgs == 0 then pure none
          else if elemPlain then pure (some (← `(tactic| (refine Refines.pushP (by assumption) ?_; pintros; heap_step))))
          else
            -- nothing says what an empty array of the model holds, but the model's own term
            let β := x.getArg! 0
            let empty := r.find? fun e => e.isAppOfArity ``Pion.Array.ofList 2 && (e.getArg! 1).isAppOf ``List.nil && !(e.getArg! 0).hasLooseBVars
            let nil? ← empty.bindM fun e => do
              let α := e.getArg! 0
              if (← synthInstance? (mkApp2 (mkConst ``Rep) α β)).isNone then return none
              return some (← Term.exprToSyntax α)
            match nil? with
            | some α => pure (some (← `(tactic| ((first | refine Refines.push_ (by assumption) (by prep) (by heap_notin) ?_ | refine Refines.push_ (rep_nil (α := $α) (by assumption)) (by prep) (by heap_notin) ?_); pintros; heap_step))))
            | none => pure (some (← `(tactic| (refine Refines.push_ (by assumption) (by prep) (by heap_notin) ?_; pintros; heap_step))))
      | some ``Rt.Array.pop => pure (some (← `(tactic| (refine Refines.popP (by assumption) ?_; pintros; heap_step))))
      | some ``Rt.Array.swap => pure (some (← `(tactic| (refine Refines.swap_ (by assumption) ?_; pintros; heap_step))))
      | some ``Rt.Array.lit =>
          if x.getAppNumArgs ≤ 2 then pure none
          else pure (some (← if elemPlain then `(tactic| (refine Refines.litP (by first | decide | (simp only [List.length_cons, List.length_nil]; decide)) ?_; pintros; heap_step)) else if (x.getArg! 2).isAppOf ``List.nil then `(tactic| (refine Refines.litNil ?_; pintros; heap_step))
          else do
            -- the literal of the model, by its length
            let k := listLen (x.getArg! 2)
            let some l := r.find? (fun e => e.isAppOfArity ``Pion.Array.ofList 2 && listLen (e.getArg! 1) == k && k.isSome) | throwError "prefine: a literal the model does not have"
            if l.hasLooseBVars then throwError "prefine: a literal of open terms"
            let xs ← Term.exprToSyntax (l.getArg! 1)
            `(tactic| (refine Refines.litR (xs := $xs) (by plit) (by first | decide | (simp only [List.length_cons, List.length_nil]; decide)) ?_; pintros; heap_step))))
      | some ``Rt.Array.make =>
        -- the program does not say which of the two it is
        if (r.find? (·.isAppOf ``Pion.FixedArray.make)).isSome then pure (some (← `(tactic| (refine Refines.makeF ?_; pintros; heap_step))))
        else pure (some (← `(tactic| (refine Refines.makeP ?_; pintros; heap_step))))
      | some ``Rt.Bytes.length => pure (some (← `(tactic| (refine Refines.lenB (by assumption) ?_; pintros))))
      | some ``Rt.Bytes.get => pure (some (← `(tactic| ((first | refine Refines.getB (by assumption) ?_ | refine Refines.getBe (by assumption) (by peq) ?_); pintros))))
      | some ``Rt.Bytes.set => pure (some (← `(tactic| (refine Refines.setB (by assumption) ?_; pintros; heap_step))))
      | some ``Rt.Bytes.new =>
        if (r.find? (·.isAppOf ``Pion.Bytes.newChecked)).isSome then pure (some (← `(tactic| (refine Refines.newB ?_; pintros; heap_step))))
        else pure (some (← `(tactic| (refine Refines.newBP ?_; pintros; heap_step))))
      | some ``Rt.Bytes.beq => pure (some (← `(tactic| refine Refines.beqB (by assumption) (by assumption) ?_)))
      | some ``Rt.ImmArray.get => pure (some (← `(tactic| ((first | refine Refines.getI ?_ | refine Refines.getIB ?_ | refine Refines.getIR (by assumption) ?_); pintros))))
      | some ``Rt.Array.clear => pure (some (← `(tactic| (refine Refines.clearP (by assumption) ?_; pintros; heap_step))))
      | some ``Rt.Array.truncate => pure (some (← `(tactic| (refine Refines.truncateP (by assumption) ?_; pintros; heap_step))))
      | some ``Rt.Array.extend => pure (some (← `(tactic| (refine Refines.extendP (by assumption) (by assumption) ?_; pintros; heap_step))))
      | some ``Rt.Array.to_imm => pure (some (← if elemPlain then `(tactic| (refine Refines.to_immP (by assumption) ?_; pintros))
          else `(tactic| (refine Refines.to_immR (by assumption) ?_; pintros))))
      | some ``Rt.Bytes.to_imm => pure (some (← `(tactic| (refine Refines.to_immBP (by assumption) ?_; pintros))))
      | some ``Rt.Array.copy => pure (some (← `(tactic| (refine Refines.copyP (by assumption) ?_; pintros; heap_step))))
      | some ``Rt.Map.new => pure (some (← `(tactic| (refine Refines.newM ?_; pintros; heap_step))))
      | some ``Rt.Map.get => pure (some (← `(tactic| refine Refines.getM (by assumption) ?_)))
      | some ``Rt.Map.contains => pure (some (← `(tactic| refine Refines.containsM (by assumption) ?_)))
      | some ``Rt.Map.set => pure (some (← `(tactic| (refine Refines.setM (by assumption) ?_; pintros; heap_step))))
      | some ``Rt.alloc => pure (some (← `(tactic| (refine Refines.allocT ?_; pintros; heap_step))))
      | some ``iDiv => pure (some (← if ← is64 x then `(tactic| (refine Refines.div64 (by pdiv) ?_; pintros)) else `(tactic| (refine Refines.div32 (by pdiv) ?_; pintros))))
      | some ``iRem => pure (some (← if ← is64 x then `(tactic| (refine Refines.rem64 (by pdiv) ?_; pintros)) else `(tactic| (refine Refines.rem32 (by pdiv) ?_; pintros))))
      | some ``uDiv => pure (some (← if ← is64 x then `(tactic| (refine Refines.udiv64 (by pdiv) ?_; pintros)) else `(tactic| (refine Refines.udiv32 (by pdiv) ?_; pintros))))
      | some ``uRem => pure (some (← if ← is64 x then `(tactic| (refine Refines.urem64 (by pdiv) ?_; pintros)) else `(tactic| (refine Refines.urem32 (by pdiv) ?_; pintros))))
      | _ => pure none
    if let some t := tacs then
      let inModel := match x.getAppFn.constName? with
        | some c => [``Rt.Array.length, ``Rt.Array.get, ``Rt.Array.set, ``Rt.Array.swap, ``Rt.Bytes.length, ``Rt.Bytes.get, ``Rt.Bytes.set, ``Rt.Bytes.new, ``Rt.ImmArray.get, ``iDiv, ``iRem, ``uDiv, ``uRem].contains c
        | none => false
      if inModel && (mbind? r).isNone && !r.isAppOfArity ``Aeneas.Std.Result.ok 2 then
        viaT (← `(tactic| refine Refines.etaR ?_))
      viaT t
      if [``Rt.alloc, ``Rt.Array.lit, ``Rt.Array.make, ``Rt.Array.copy, ``Rt.Bytes.new, ``Rt.Map.new].contains (x.getAppFn.constName?.getD .anonymous) then
        if let .lam n _ b _ := m.appArg!.consumeMData then
          let n := match b.consumeMData with | .letE n' _ (.bvar 0) _ _ => n' | _ => n
          nameAddr (nameStr n) (← getLCtx)
      return
    if x.isAppOf ``ForIn.forIn && x.getAppNumArgs ≥ 2 then
      let t0 := x.getAppArgs[x.getAppNumArgs - 2]!
      let some (rx, _) := mbind? r | throwError "prefine: a loop the model does not have"
      unless rx.isAppOfArity ``Aeneas.Std.loop 4 do throwError "prefine: a loop the model does not have"
      let s0 := rx.getArg! 3
      let β ← whnfR (rx.getArg! 1)
      let sn ← patNames (rx.getArg! 2)
      if ← emptyReps G.H s0 sn then return
      if ← closeReps G.H s0 then return
      let tn ← withLocalDeclD `t (← inferType t0) fun t =>
        return letNames t (mkApp2 x.appArg! (mkConst ``Unit.unit) t).headBeta
      if β.isAppOf ``Sum then
        unless t0.isAppOfArity ``Prod.mk 4 do throwError "prefine: a loop without state"
        let I ← mkInv G.H s0 (← inferType (t0.getArg! 3)) (some (t0.getArg! 3)) sn
          (tn.filterMap fun (p, n) => if p.startsWith "2" then some ((p.drop 1).toString, n) else none)
        let fs ← facts G.H
        let _ := fs
        let I ← Term.exprToSyntax I
        let q ← Term.exprToSyntax (← finalQ)
        viaT (← `(tactic| refine Refines.bind (Q' := LoopQ $q $I) (Refines.forever (LoopI $I) ⟨rfl, ?_⟩ ?_) ?_))
      else
        let I ← Term.exprToSyntax (← mkInv G.H s0 (← inferType t0) (some t0) sn tn)
        viaT (← `(tactic| refine Refines.bind (Q' := $I) (Refines.forever $I ?_ ?_) ?_))
      viaT (← `(tactic| on_goal 3 => pintros))
      viaT (← `(tactic| on_goal 2 => pintros))
      viaT (← `(tactic| on_goal 1 => (beta_reduce; pfin)))
      return
    if let some l ← callLemma x then
      -- the same numbers on both sides first: to compare calls by what they do takes very long
      if (bind? m).isSome then if let some (rx, _) := mbind? r then
        if let (some c, some c') := (rx.getAppFn.constName?, x.getAppFn.constName?) then
          if `Px ++ c == c' && rx.getAppNumArgs == x.getAppNumArgs then
            let G := { G with m := m, r := r, all := mkAppN G.all.getAppFn ((G.all.getAppArgs.set! 5 r).set! 6 m) }
            if ← alignArgs g G x rx x.getAppNumArgs then return
      let lName := l.raw.getId
      let lType := (← getConstInfo lName).type
      let isPlainCall ← forallTelescope lType fun _ body => do
        let b := body.consumeMData
        if b.isAppOfArity ``Refines 8 then
          let α := b.getArg! 1
          let β := b.getArg! 2
          if α == β || (← withReducible (isDefEq α β)) then isPlain β else pure false
        else pure false
      let synthInsts (mvs : Array Lean.Expr) (bis : Array BinderInfo) (requireAll : Bool) : TacticM Unit := do
        for (mv, bi) in mvs.zip bis do
          if bi.isInstImplicit then
            let m := mv.mvarId!
            if !(← m.isAssigned) then
              let mt ← instantiateMVars (← m.getType)
              if !mt.hasExprMVar then
                if let some inst ← m.withContext (synthInstance? mt) then
                  m.assign inst
                else if requireAll then
                  throwError "prefine: failed to synthesize instance{indentExpr mt}"
              else if requireAll then
                throwError "prefine: unresolved instance metavariable{indentExpr mt}"
      let applyCall (useCallP useEqM : Bool) (ctx : PfinCtx) : TacticM Unit := do
        let g ← getMainGoal
        let callName := if useCallP then ``Refines.callP else ``Refines.call
        let callConst ← mkConstWithFreshMVarLevels callName
        let callTy ← g.withContext (inferType callConst)
        let (cmvs, cbis, cBody) ← g.withContext (forallMetaTelescope callTy)
        let hGoal := cmvs[cmvs.size - 2]!.mvarId!
        let contGoal := cmvs[cmvs.size - 1]!.mvarId!
        unless ← g.withContext (isDefEq (← g.getType) cBody) do
          throwError "prefine: {callName} mismatch"
        g.assign (mkAppN callConst cmvs)
        let (subH, eqGoal?, eqMvs, eqBis) ← if useEqM then
            let eqConst ← mkConstWithFreshMVarLevels ``Refines.eqM
            let eqTy ← hGoal.withContext (inferType eqConst)
            let (emvs, ebis, eBody) ← hGoal.withContext (forallMetaTelescope eqTy)
            let sh := emvs[emvs.size - 2]!.mvarId!
            let eg := emvs[emvs.size - 1]!.mvarId!
            unless ← hGoal.withContext (isDefEq (← hGoal.getType) eBody) do
              throwError "prefine: eqM mismatch"
            hGoal.assign (mkAppN eqConst emvs)
            pure (sh, some eg, emvs, ebis)
          else pure (hGoal, none, #[], #[])
        let lConst ← mkConstWithFreshMVarLevels lName
        let lTy ← subH.withContext (inferType lConst)
        let (mvs, bis, appTy) ← subH.withContext (forallMetaTelescope lTy)
        let lApp := mkAppN lConst mvs
        unless ← subH.withContext (isDefEq (← subH.getType) appTy) do
          throwError "prefine: call type mismatch"
        subH.assign lApp
        synthInsts mvs bis false
        synthInsts eqMvs eqBis false
        synthInsts cmvs cbis false
        for (mv, bi) in mvs.zip bis do
          if bi.isExplicit then
            let m := mv.mvarId!
            if ← m.isAssigned then continue
            setGoals [m]
            evalPargWith (some ctx)
            unless (← getGoals).isEmpty do
              throwError "parg: unsolved goals"
        synthInsts mvs bis true
        synthInsts eqMvs eqBis true
        synthInsts cmvs cbis true
        if let some eg := eqGoal? then
          if !(← eg.isAssigned) then
            setGoals [eg]
            evalTactic (← `(tactic| congr 1 <;> peq))
            unless (← getGoals).isEmpty do
              throwError "prefine: eqM unsolved"
        for mv in mvs do
          let m := mv.mvarId!
          unless (← m.isAssigned) && !(← instantiateMVars mv).hasExprMVar do
            throwError "prefine: unassigned call argument{indentExpr (← m.getType)}"
        for i in [0:cmvs.size - 1] do
          let mv := cmvs[i]!
          let m := mv.mvarId!
          unless (← m.isAssigned) && !(← instantiateMVars mv).hasExprMVar do
            throwError "prefine: unassigned call parameter{indentExpr (← m.getType)}"
        for i in [0:eqMvs.size] do
          let mv := eqMvs[i]!
          let m := mv.mvarId!
          unless (← m.isAssigned) && !(← instantiateMVars mv).hasExprMVar do
            throwError "prefine: unassigned eqM parameter{indentExpr (← m.getType)}"
        setGoals [contGoal]
      let s ← saveState
      let mut why : Array String := #[]
      let tries := if isPlainCall then
          [(true, false), (false, false), (true, true), (false, true)]
        else
          [(false, false), (true, false), (false, true), (true, true)]
      let callCtx ← (← getMainGoal).withContext buildPfinCtx
      for (useCallP, useEqM) in tries do
        try
          let slow := prefine.slow.get (← getOptions); let t0 ← IO.monoMsNow
          if slow then
            IO.eprintln s!"    > applyCall {lName} callP={useCallP} eqM={useEqM}"
          tryCatchRuntimeEx (do
              applyCall useCallP useEqM callCtx
              if slow then IO.eprintln s!"    < {(← IO.monoMsNow) - t0}ms, {(← getGoals).length} goals")
            fun e => do
              if slow then IO.eprintln s!"    < error {(← IO.monoMsNow) - t0}ms {((← e.toMessageData.toString).take 700).toString.replace "\n" " "}"
              if e.isRuntime then
                throwError "prefine: runtime exception ({e.toMessageData})"
              throw e
          viaT (← `(tactic| all_goals pintros))
          viaT (← `(tactic| all_goals heap_step))
          return
        catch e =>
          s.restore
          callCtx.sfRef.set none
          let m ← e.toMessageData.toString
          why := why.push (if m.length > 900 then (m.take 900).toString ++ " ..." else m)
      throwError "prefine: no way to use {lName}\n{"\n".intercalate (why.toList.map ("  @@ " ++ ·))}"
    throwError "prefine: cannot step{indentExpr x}"
  -- the end of a path inside a branch that others meet
  if m.isApp && m.getAppFn.isFVar then
    let s ← saveState
    try
      if ← endPath r m then return
    catch e =>
      s.restore
      -- the model still has to choose
      let x := (mbind? r).elim r (·.1)
      if x.isAppOf ``ite then return ← viaT (← `(tactic| piteL))
      if let some a ← matchMatcherApp? x then
        for d in a.discrs do if ← splitOnVar d then return
        for d in a.discrs do if ← splitOther d then return
      throw e
  if (bind? m).isNone && m.getAppFn.isConst then
    if (mbind? r).isSome || r.isAppOfArity ``Aeneas.Std.Result.ok 2 then return ← viaT (← `(tactic| refine Refines.etaP ?_))
    else return ← viaT (← `(tactic| refine Refines.eta2 ?_))
  throwError "prefine: cannot step{indentExpr m}"

elab "prefine" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let G ← getR g
  let q ← whnfR G.Q
  unless q.isAppOf ``Ok && q.getAppNumArgs ≥ 3 do throwError "prefine: the goal does not end in `Ok`"
  let hto ← mkAppM ``Heap.To #[q.getArg! 0, G.H, G.H]
  let (_, g) ← (← g.assert (← mkFreshUserName `ht) hto (← mkAppOptM ``Heap.To.refl #[some (q.getArg! 0), some G.H])).intro1P
  let (_, g) ← (← g.assert (← mkFreshUserName `hQ) (← mkAppM ``FinalQ #[q]) (mkConst ``True.intro)).intro1P
  -- the sets of cells that are there from the start
  let mut g1 := g
  let mut had : Array Lean.Expr := #[]
  for d in ← g.withContext getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Heap.rep 7 && !had.contains (t.getArg! 1) then
      had := had.push (t.getArg! 1)
      g1 := (← (← g1.assert (← mkFreshUserName `had) (← mkAppM ``Heap.Had #[t.getArg! 0, t.getArg! 1])
        (← mkAppM ``Heap.rep.dom #[.fvar d.fvarId])).intro1P).2
  replaceMainGoal (← tidyReps g1)
  let mut todo ← getGoals
  let mut n := 0
  while !todo.isEmpty do
    let g := todo.head!
    if ← g.isAssigned then todo := todo.tail!; continue
    n := n + 1
    if n > 3000 then throwError "prefine: no end at {g}"
    setGoals [g]
    let t ← IO.monoMsNow; let hb ← IO.getNumHeartbeats
    -- the bound on heartbeats is on a step, not on how many steps a function has
    let s ← saveState
    tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := 300000 * 1000 }) <| withCurrHeartbeats (Tactic.withoutRecover (evalTactic (← `(tactic| pstep)))))
      fun e => do
        let m ← addMessageContext m!"{e.toMessageData}\nat {g}"
        s.restore; setGoals [g]
        tryCatchRuntimeEx (Tactic.withoutRecover (evalTactic (← `(tactic| pabsurd)))) fun _ => do s.restore; throwError m
    if prefine.slow.get (← getOptions) then
      IO.eprintln s!"{n} {(← IO.monoMsNow) - t}ms {((← IO.getNumHeartbeats) - hb) / 1000} left {todo.length} {((← ppGoal g).pretty.splitOn "⊢").getLast!.take 160 |>.toString.replace "\n" " "}"
    todo := (← getGoals) ++ todo.tail!
  setGoals []
end PionLean.Sem
