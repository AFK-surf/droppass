import PionLean.Refine.Loop
import PionLean.Sem.Rt
import PionLean
/-!
Functional correctness of extracted functions against a model in `Result`.

`Triple m H Q`: run alone on the cells `H`, `m` is never stuck, and when it returns `b` with
the cells `H'`, `Q b H'` holds. Panics and divergence are allowed. `Refines H r m Q` adds that the
model `r` then returned a value as well, related to `b` by `Q`.
-/

namespace PionLean.Sem
open Iris Iris.BI Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.Std
open Aeneas.Data.Coinductive
open Aeneas.Std (Result ControlFlow)

abbrev Heap := PionMapF Val

def Heap.at (H : Heap) (α : Type) [Codec α] (a : Addr) (x : α) : Prop :=
  Iris.Std.get? H a.loc = some (Codec.encode x)

def Heap.put (H : Heap) {α : Type} [Codec α] (a : Addr) (x : α) : Heap :=
  Iris.Std.insert H a.loc (Codec.encode x)

section
variable {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF]
local bi (IProp GF)

def traceN : Namespace := nroot.@"trace"
def traced : IProp GF := inv traceN (iprop(∃ t : Trace, traceIs t))
instance : Persistent (PROP := IProp GF) traced := by unfold traced; infer_instance

def own (H : Heap) : IProp GF := iprop([∗map] l ↦ v ∈ H, pointsTo l (.own 1) v)

theorem own_get {H : Heap} {l : Loc} {v : Val} (h : Iris.Std.get? H l = some v) :
    own H ⊢ (l ↦ v) ∗ ((l ↦ v) -∗ own H) := by
  unfold own; exact (BigSepM.bigSepM_lookup_acc h).1

theorem own_set {H : Heap} {l : Loc} {v : Val} (h : Iris.Std.get? H l = some v) :
    own H ⊢ (l ↦ v) ∗ (∀ w, (l ↦ w) -∗ own (Iris.Std.insert H l w)) := by
  unfold own; exact BigSepM.bigSepM_insert_acc h

theorem own_new {H : Heap} {l : Loc} {v : Val} :
    own H ∗ (l ↦ v) ⊢ ⌜Iris.Std.get? H l = none⌝ ∗ own (Iris.Std.insert H l v) := by
  cases hg : Iris.Std.get? H l with
  | some w =>
    iintro ⟨H, Hl⟩
    icases own_get hg $$ H with ⟨Hw, _⟩
    iexfalso
    iapply pointsTo_one_excl l (.own 1) w v $$ [$Hw $Hl]
  | none =>
    unfold own
    iintro ⟨H, Hl⟩
    isplitr
    · ipureintro; rfl
    iapply (BigSepM.bigSepM_insert hg).2
    iframe

theorem wpM_panic {α : Type} [Codec α] (msg : String) (Ψ : α → IProp GF) :
    traced ⊢ wpM (panicM msg : PionM α) Ψ := by
  have he : liftVal (panicM msg : PionM α) = panicE msg := by
    unfold liftVal panicM panicE failM
    rw [itree_vis_bind]; congr 1; funext x; exact x.elim
  have hN : (↑traceN : CoPset) ⊆ ⊤ := by
    exact CoPset.subseteq_top
  unfold wpM traced
  rw [he]
  iintro #Hi
  iapply wp_panic_fupd msg ⊤ (⊤ \ ↑traceN)
  imod inv_acc (E := ⊤) (N := traceN) hN $$ Hi with ⟨⟨%t, Ht⟩, Hc⟩
  imodintro
  iexists t
  iframe Ht
  iintro Ht
  iapply Hc
  inext
  iexists _
  iexact Ht
end

/-- What may be assumed for good: the code of recursive functions, and what is known of them. -/
structure Ctx where
  p : ∀ {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF], IProp GF
  pers : ∀ {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF], Persistent (PROP := IProp GF) p

def Ctx.holds (Γ : Ctx) {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF] : IProp GF :=
  iprop(Γ.p ∗ traced)
instance (Γ : Ctx) {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF] :
    Persistent (PROP := IProp GF) Γ.holds := by
  have := Γ.pers (hlc := hlc) (GF := GF)
  unfold Ctx.holds; infer_instance

structure Triple (Γ : Ctx) {β : Type} [Codec β] (m : PionM β) (H : Heap) (Q : β → Heap → Prop) : Prop where
  out : ∀ {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF],
    iprop(Γ.holds ∗ own H) ⊢ wpM (hlc := hlc) (GF := GF) m
      (fun b => iprop(∃ H' : Heap, ⌜Q b H'⌝ ∗ own H'))

namespace Triple
variable {Γ : Ctx} {α β : Type} [Codec α] [Codec β] {H : Heap}

theorem ret {b : β} {Q : β → Heap → Prop} (h : Q b H) : Triple Γ (pure b) H Q := by
  constructor
  intro _ _ _
  iintro ⟨_, H⟩
  iapply wpM_ret
  iexists H
  iframe
  ipureintro; exact h

theorem panic {msg : String} {Q : β → Heap → Prop} : Triple Γ (panicM msg) H Q := by
  constructor
  intro _ _ _
  iintro ⟨Ht, _⟩
  unfold Ctx.holds
  icases Ht with ⟨_, Ht⟩
  iapply wpM_panic $$ Ht

theorem bind {m : PionM α} {f : α → PionM β} {Q' : α → Heap → Prop} {Q : β → Heap → Prop}
    (hm : Triple Γ m H Q') (hf : ∀ a H', Q' a H' → Triple Γ (f a) H' Q) : Triple Γ (m >>= f) H Q := by
  constructor
  intro _ _ _
  iintro ⟨#Ht, H⟩
  iapply wpM_bind
  iapply wpM_wand $$ [H]
  · iapply hm.out; iframe; iexact Ht
  iintro %a ⟨%H', %hq, H⟩
  iapply (hf a H' hq).out; iframe; iexact Ht

theorem mono {m : PionM β} {Q Q' : β → Heap → Prop} (hm : Triple Γ m H Q)
    (h : ∀ b H', Q b H' → Q' b H') : Triple Γ m H Q' := by
  constructor
  intro _ _ _
  iintro H
  iapply wpM_wand $$ [H]
  · iapply hm.out; iexact H
  iintro %b ⟨%H', %hq, H⟩
  iexists H'; iframe
  ipureintro; exact h b H' hq

theorem load {a : Addr} {x : α} {Q : α → Heap → Prop} (hg : H.at α a x) (h : Q x H) :
    Triple Γ (Rt.load α a) H Q := by
  constructor
  intro _ _ _
  unfold Rt.load
  iintro ⟨_, H⟩
  icases own_get hg $$ H with ⟨Hl, Hc⟩
  iapply wpM_read (a.ref α) (.own 1) x
  iframe Hl
  iintro !> Hl
  iexists H
  isplitr
  · ipureintro; exact h
  iapply Hc $$ Hl

theorem store {a : Addr} {x0 : Val} {x : α} {Q : Unit → Heap → Prop}
    (hg : Iris.Std.get? H a.loc = some (x0)) (hx : ∃ y : α, x0 = Codec.encode y) (h : Q () (H.put a x)) :
    Triple Γ (Rt.store α a x) H Q := by
  constructor
  intro _ _ _
  obtain ⟨y, rfl⟩ := hx
  unfold Rt.store
  iintro ⟨_, H⟩
  icases own_set hg $$ H with ⟨Hl, Hc⟩
  iapply wpM_write (a.ref α) y x
  iframe Hl
  iintro !> Hl
  iexists H.put a x
  isplitr
  · ipureintro; exact h
  unfold Heap.put
  iapply Hc $$ Hl

theorem alloc {x : α} {Q : Addr → Heap → Prop}
    (h : ∀ a : Addr, Iris.Std.get? H a.loc = none → Q a (H.put a x)) :
    Triple Γ (Rt.alloc α x) H Q := by
  constructor
  intro _ _ _
  unfold Rt.alloc
  iintro ⟨_, H⟩
  iapply wpM_bind
  iapply wpM_alloc
  iintro !> %r Hl
  icases own_new $$ [$H $Hl] with ⟨%hn, H⟩
  iapply wpM_ret
  iexists _
  iframe H
  ipureintro
  exact h ⟨r.loc⟩ hn

theorem loop {σ : Type} [Codec σ] {body : σ → PionM (σ ⊕ β)} (I : σ → Heap → Prop)
    {Q : β → Heap → Prop}
    (hs : ∀ s H, I s H → Triple Γ (body s) H fun r H' => match r with
      | .inl s' => I s' H' | .inr y => Q y H')
    {s : σ} (h : I s H) : Triple Γ (loopM body s) H Q := by
  constructor
  intro _ _ _
  iintro ⟨#Ht, H⟩
  iapply loopM_wp (fun s => iprop(Γ.holds ∗ ∃ H, ⌜I s H⌝ ∗ own H)) _ body ?_ s
  · intro s
    iintro ⟨#Ht, %H, %hi, H⟩
    iapply wpM_wand $$ [H]
    · iapply (hs s H hi).out; iframe; iexact Ht
    iintro %r ⟨%H', %hq, H⟩
    cases r with
    | inl s' => isimp only []; iframe Ht; iexists H'; iframe; ipureintro; exact hq
    | inr y => isimp only []; iexists H'; iframe; ipureintro; exact hq
  · iframe Ht; iexists H; iframe; ipureintro; exact h

end Triple

theorem panic_bind {α β : Type} {s : String} {g : α → PionM β} : (panicM s >>= g) = panicM s := by
  show ITree.bind (ITree.vis _ _) _ = _
  rw [itree_vis_bind]; unfold panicM failM; congr 1; funext x; exact x.elim

def Refines (Γ : Ctx) {α β : Type} [Codec β] (H : Heap) (r : Result α) (m : PionM β)
    (Q : α → β → Heap → Prop) : Prop :=
  Triple Γ m H fun b H' => ∃ a, r = .ok a ∧ Q a b H'

end PionLean.Sem
