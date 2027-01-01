import PionLean.Refine.Triple
import PionLean.Sem.Extract
/-!
Calls through the code table, and functions that call each other.

`CallSpec` says what one call does. `Ctx.know Γ P` is `Γ` with all of `P` known, and `Ctx.recur` proves a
set of calls from the bodies of the functions, each of which may use the whole set for its own calls.
-/
namespace PionLean.Sem
open Iris Iris.BI Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.Std
open Aeneas.Data.Coinductive

/-- A call through the code table with the cells `H`, and what holds when it returns. -/
structure CallSpec where
  β : Type
  [c : Codec β]
  id : ClosId
  env : List Val
  args : List Val
  H : Heap
  Q : β → Heap → Prop
attribute [instance] CallSpec.c

def CallSpec.prog (s : CallSpec) : PionM s.β := callT s.β s.id s.env s.args

/-- These functions are in the code table. -/
class Ctx.HasCode (Γ : Ctx) (cs : List (ClosId × (List Val → List Val → Expr))) : Prop where
  out : ∀ {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF],
    Γ.p (hlc := hlc) (GF := GF) ⊢ ⌜∀ c ∈ cs, PionGS.ct (hlc := hlc) (GF := GF) c.1 = some c.2⌝

/-- All calls of `P` do what it says. -/
class Ctx.Knows (Γ : Ctx) (P : CallSpec → Prop) : Prop where
  out : ∀ s, P s → Triple Γ s.prog s.H s.Q

section
variable {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF]
local bi (IProp GF)

/-- What `P` says, as a proposition of the logic. -/
def CallSpec.all (P : CallSpec → Prop) : IProp GF :=
  iprop(□ ∀ s : CallSpec, ⌜P s⌝ -∗ own s.H -∗
    wpM s.prog (fun b => iprop(∃ H' : Heap, ⌜s.Q b H'⌝ ∗ own H')))
instance (P : CallSpec → Prop) : Persistent (PROP := IProp GF) (CallSpec.all P) := by
  unfold CallSpec.all; infer_instance

theorem wpM_callT {β : Type} [Codec β] {id : ClosId} {env args : List Val} {code : List Val → List Val → Expr}
    {m : PionM β} {Ψ : β → IProp GF} (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some code)
    (hm : code env args = liftVal m) : ▷ wpM m Ψ ⊢ wpM (callT β id env args) Ψ := by
  have hb : callT β id env args = (callE id env args >>= decodeM β) := rfl
  rw [hb]
  refine Entails.trans ?_ (wpM_bind _ _ _)
  have hl : liftVal (callE id env args) = callE id env args := by
    show (callE id env args).bind ITree.ret = _
    exact _root_.bind_pure (callE id env args)
  unfold wpM
  rw [hl]
  refine Entails.trans ?_ (wp_call hct)
  rw [hm]
  iintro H
  inext
  iapply wp_wand $$ H
  iintro %v ⟨%a, %hv, H⟩
  iexists v
  isplitr
  · ipureintro; rfl
  subst hv
  have hd : decodeM β (Codec.encode a) = pure a := by unfold decodeM; rw [Codec.decode_encode]
  beta_reduce
  rw [hd, liftVal_pure]
  iapply wp_value'
  iexists a
  iframe
  ipureintro; rfl
end

def Ctx.know (Γ : Ctx) (P : CallSpec → Prop) : Ctx where
  p := iprop(Γ.p ∗ CallSpec.all P)
  pers := by
    intro hlc GF _
    have := Γ.pers (hlc := hlc) (GF := GF)
    infer_instance

instance {Γ : Ctx} {P : CallSpec → Prop} {cs} [h : Γ.HasCode cs] : (Γ.know P).HasCode cs where
  out := by
    intro hlc GF _
    refine Entails.trans ?_ h.out
    show iprop(Γ.p ∗ CallSpec.all P) ⊢ _
    iintro ⟨H, _⟩
    iexact H

instance {Γ : Ctx} {P : CallSpec → Prop} : (Γ.know P).Knows P where
  out := by
    intro s hs
    constructor
    intro hlc GF _
    show iprop(((Γ.p ∗ CallSpec.all P) ∗ traced) ∗ own s.H) ⊢ _
    unfold CallSpec.all
    iintro ⟨⟨⟨_, #HP⟩, _⟩, H⟩
    iapply HP $$ [] H
    ipureintro; exact hs

/-- Calls do what `P` says when the bodies do, with calls that do what `P` says. -/
theorem Ctx.recur {Γ : Ctx} {P : CallSpec → Prop} {cs : List (ClosId × (List Val → List Val → Expr))}
    [hc : Γ.HasCode cs]
    (h : ∀ s, P s → ∃ (code : List Val → List Val → Expr) (m : PionM s.β), (s.id, code) ∈ cs ∧
      code s.env s.args = liftVal m ∧ Triple (Γ.know P) m s.H s.Q) : Γ.Knows P := by
  have key : ∀ {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF],
      Γ.holds ⊢ CallSpec.all (hlc := hlc) (GF := GF) P := by
    intro hlc GF _
    have := Γ.pers (hlc := hlc) (GF := GF)
    unfold Ctx.holds
    iintro ⟨#Hp, #Ht⟩
    ihave %hct := hc.out (hlc := hlc) (GF := GF) $$ Hp
    iloeb as IH
    conv => rhs; unfold CallSpec.all
    imodintro
    iintro %s %hs H
    obtain ⟨code, m, hmem, hm, ht⟩ := h s hs
    unfold CallSpec.prog
    iapply wpM_callT (hct _ hmem) hm
    inext
    iapply ht.out
    unfold Ctx.holds
    iframe H
    iframe Ht
    iapply (show iprop(Γ.p ∗ CallSpec.all P) ⊢ (Γ.know P).p from by
      show iprop(Γ.p ∗ CallSpec.all P) ⊢ iprop(Γ.p ∗ CallSpec.all P)
      iintro H
      iexact H)
    iframe Hp
    iexact IH
  constructor
  intro s hs
  constructor
  intro hlc GF _
  iintro ⟨#Hh, H⟩
  ihave #Ha := key (hlc := hlc) (GF := GF) $$ Hh
  unfold CallSpec.all
  iapply Ha $$ [] H
  ipureintro; exact hs

theorem Ctx.Knows.ref {Γ : Ctx} {P : CallSpec → Prop} (h : Γ.Knows P) {α β : Type} [c : Codec β] {id : ClosId}
    {env args : List Val} {H : Heap} {r : Aeneas.Std.Result α} {Q : α → β → Heap → Prop}
    (hs : P { β := β, id, env, args, H, Q := fun b H' => ∃ a, r = .ok a ∧ Q a b H' }) :
    Refines Γ H r (callT β id env args) Q := h.out _ hs

end PionLean.Sem
#print axioms PionLean.Sem.Ctx.recur
