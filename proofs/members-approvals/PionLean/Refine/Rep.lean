import PionLean.Refine.Rules
/-!
How a value of the model is laid out in the heap.

`H.rep F x y`: the program's `y` stands for the model's `x`, and every cell this depends on is
in `F`. Everything a call may do to the heap is said with two sets: the cells it may write (`S`)
and the cells its result may share (`T`); all others keep their content, and what else the result
needs is new.
-/

/-- A value that branches or a loop make anew may share cells with what the result may share cells with. -/
register_option prefine.weak : Bool := { defValue := false }
/-- Prints how long each step of `prefine` takes. -/
register_option prefine.slow : Bool := { defValue := false }

namespace PionLean.Sem
open Iris.Std
open Aeneas.Std (Result ControlFlow)

abbrev Locs := Loc → Prop
def Locs.none : Locs := fun _ => False
def Locs.Disj (A B : Locs) : Prop := ∀ l, A l → B l → False
def Locs.or (A B : Locs) : Locs := fun l => A l ∨ B l
def Locs.one (a : Addr) : Locs := fun l => l = a.loc
/-- The cells of `F` that belong to the field `i` of an object, by the numbering `t`. -/
def Locs.Part (F : Locs) (t : Loc → Nat) (i : Nat) : Locs := fun l => F l ∧ t l = i
theorem Locs.Part.disj {F : Locs} {t : Loc → Nat} {i j : Nat} (h : i ≠ j) : (F.Part t i).Disj (F.Part t j) :=
  fun _ a b => h (a.2.symm.trans b.2)
theorem Locs.Part.notin {F : Locs} {t : Loc → Nat} {i : Nat} {l : Loc} (h : t l = 0) (hi : 0 ≠ i) : ¬ F.Part t i l :=
  fun a => hi (h.symm.trans a.2)
theorem Locs.Part.disjOne {F : Locs} {t : Loc → Nat} {i : Nat} {a : Addr} (h : t a.loc = 0) (hi : 0 ≠ i) :
    (F.Part t i).Disj (.one a) := fun _ b c => by cases c; exact Locs.Part.notin h hi b
/-- The numbering with the new cells `¬ F` under `k`. -/
noncomputable def Locs.retag (F : Locs) (t : Loc → Nat) (k : Nat) : Loc → Nat := fun l => open Classical in if F l then t l else k
theorem Locs.retag_old {F G : Locs} {t : Loc → Nat} {k i : Nat} {l : Loc} (h : F.Part t i l) :
    (F.or G).Part (F.retag t k) i l := ⟨.inl h.1, by unfold Locs.retag; rw [if_pos h.1]; exact h.2⟩
theorem Locs.retag_new {F G : Locs} {t : Loc → Nat} {k : Nat} {l : Loc} (hd : G.Disj F) (h : G l) :
    (F.or G).Part (F.retag t k) k l := ⟨.inr h, by unfold Locs.retag; rw [if_neg (hd l h)]⟩
theorem Locs.Disj.symm {A B : Locs} (h : A.Disj B) : B.Disj A := fun l b a => h l a b

class Rep (α : Type) (β : outParam Type) where
  rel : Heap → Locs → α → β → Prop
  mono : ∀ {H F F' x y}, (∀ l, F l → F' l) → rel H F x y → rel H F' x y
  frame : ∀ {H H' : Heap} {F x y}, (∀ l, F l → Iris.Std.get? H' l = Iris.Std.get? H l) → rel H F x y → rel H' F x y

/-- Types without heap parts stand for themselves. -/
class Plain (α : Type) : Prop where
instance (priority := low) {α : Type} [Plain α] : Rep α α where
  rel _ _ x y := x = y
  mono _ h := h
  frame _ h := h

instance : Plain Bool := {}
instance : Plain Unit := {}
instance {ty} : Plain (Aeneas.Std.IScalar ty) := {}
instance {ty} : Plain (Aeneas.Std.UScalar ty) := {}

instance {α β : Type} [Codec β] [Rep α β] : Rep (Pion.Array α) Addr where
  rel H F xs a := F a.loc ∧ ∃ ys : List β, H.at (List β) a ys ∧
    List.Forall₂ (Rep.rel H (fun l => F l ∧ l ≠ a.loc)) xs.val ys ∧ ys.length ≤ Rt.maxLen
  mono h := by
    rintro ⟨h1, ys, h2, h3, h4⟩
    exact ⟨h _ h1, ys, h2, h3.imp fun _ _ => Rep.mono fun l hl => ⟨h l hl.1, hl.2⟩, h4⟩
  frame h := by
    rintro ⟨h1, ys, h2, h3, h4⟩
    exact ⟨h1, ys, (h _ h1).trans h2, h3.imp fun _ _ => Rep.frame fun l hl => h l hl.1, h4⟩

/-- The halves have cells of their own. -/
instance {α β α' β' : Type} [Rep α β] [Rep α' β'] : Rep (α × α') (β × β') where
  rel H F x y := ∃ t : Loc → Nat, Rep.rel H (F.Part t 0) x.1 y.1 ∧ Rep.rel H (F.Part t 1) x.2 y.2
  mono h := fun ⟨t, a, b⟩ => ⟨t, Rep.mono (fun l hl => ⟨h l hl.1, hl.2⟩) a, Rep.mono (fun l hl => ⟨h l hl.1, hl.2⟩) b⟩
  frame h := fun ⟨t, a, b⟩ => ⟨t, Rep.frame (fun l hl => h l hl.1) a, Rep.frame (fun l hl => h l hl.1) b⟩

instance {α β : Type} [Rep α β] : Rep (Option α) (Option β) where
  rel H F x y := match x, y with
    | none, none => True
    | some a, some b => Rep.rel H F a b
    | _, _ => False
  mono h := by rename_i x y; cases x <;> cases y <;> simp only [imp_self]; exact Rep.mono h
  frame h := by rename_i x y; cases x <;> cases y <;> simp only [imp_self]; exact Rep.frame h

instance {α β α' β' : Type} [Rep α β] [Rep α' β'] : Rep (Pion.Res α α') (β ⊕ β') where
  rel H F x y := match x, y with
    | .Ok a, .inl b => Rep.rel H F a b
    | .Err a, .inr b => Rep.rel H F a b
    | _, _ => False
  mono h := by rename_i x y; cases x <;> cases y <;> simp only [imp_self] <;> exact Rep.mono h
  frame h := by rename_i x y; cases x <;> cases y <;> simp only [imp_self] <;> exact Rep.frame h

structure Heap.rep (H : Heap) (F : Locs) {α β : Type} [Rep α β] (x : α) (y : β) : Prop where
  rel : Rep.rel H F x y
  dom : ∀ l, F l → Iris.Std.get? H l ≠ none

/-- Only cells in `S` changed; there may be new ones. -/
def Heap.Upd (S : Locs) (H H' : Heap) : Prop :=
  ∀ l, ¬ S l → Iris.Std.get? H l ≠ none → Iris.Std.get? H' l = Iris.Std.get? H l

/-- No cell of `H` is gone. -/
def Heap.Dom (H H' : Heap) : Prop := ∀ l, Iris.Std.get? H l ≠ none → Iris.Std.get? H' l ≠ none

/-- `F` is within `T`, up to cells that `H` does not have. -/
def Heap.From (H : Heap) (T F : Locs) : Prop := ∀ l, F l → T l ∨ Iris.Std.get? H l = none

theorem Locs.Disj.orL {A B C : Locs} (h : A.Disj C) (h' : B.Disj C) : (A.or B).Disj C := fun l a c => a.elim (h l · c) (h' l · c)
theorem Locs.Disj.orR {A B C : Locs} (h : C.Disj A) (h' : C.Disj B) : C.Disj (A.or B) := fun l c a => a.elim (h l c) (h' l c)
theorem Locs.Disj.partL {A C : Locs} {t : Loc → Nat} {i : Nat} (h : A.Disj C) : (A.Part t i).Disj C := fun l a c => h l a.1 c
theorem Locs.Disj.partR {A C : Locs} {t : Loc → Nat} {i : Nat} (h : C.Disj A) : C.Disj (A.Part t i) := fun l c a => h l c a.1
theorem Locs.Disj.notin {S : Locs} {a : Addr} (h : S.Disj (.one a)) : ¬ S a.loc := fun hs => h _ hs rfl
theorem Heap.From.or {H : Heap} {T A B : Locs} (h : H.From T A) (h' : H.From T B) : H.From T (A.or B) := fun l a => a.elim (h l) (h' l)
theorem Heap.From.part {H : Heap} {T A : Locs} {t : Loc → Nat} {i : Nat} (h : H.From T A) : H.From T (A.Part t i) := fun l a => h l a.1
theorem Heap.From.new {H : Heap} {T A : Locs} (h : H.From .none A) : H.From T A := fun l a => (h l a).imp (·.elim) id
theorem Heap.From.toL {H : Heap} {T T' A : Locs} (h : H.From T A) : H.From (T.or T') A := fun l a => (h l a).imp .inl id
theorem Heap.From.toR {H : Heap} {T T' A : Locs} (h : H.From T' A) : H.From (T.or T') A := fun l a => (h l a).imp .inr id

theorem Heap.From.trans {H : Heap} {T G F : Locs} (h : H.From T G) (h' : H.From G F) : H.From T F := fun l a =>
  (h' l a).elim (h l) .inr
theorem Heap.From.mem {H : Heap} {T : Locs} {a : Addr} (h : T a.loc) : H.From T (.one a) := fun _ e => .inl (e ▸ h)
theorem Locs.Disj.mem {G C : Locs} {a : Addr} (h : G.Disj C) (ha : G a.loc) : (Locs.one a).Disj C := fun l e c => h l (e ▸ ha) c

/-- The cells of `F` are in `H`. -/
def Heap.Has (H : Heap) (F : Locs) : Prop := ∀ l, F l → Iris.Std.get? H l ≠ none

structure Heap.To (S : Locs) (H H' : Heap) : Prop where
  upd : H.Upd S H'
  dom : H.Dom H'

namespace Heap.To
variable {S S' : Locs} {H H' H'' : Heap}
theorem refl : Heap.To S H H := ⟨fun _ _ _ => rfl, fun _ h => h⟩
theorem mono (h : Heap.To S H H') (hs : ∀ l, S l → S' l) : Heap.To S' H H' :=
  ⟨fun l hl => h.upd l fun h => hl (hs l h), h.dom⟩
theorem trans (h : Heap.To S H H') (h' : Heap.To S H' H'') : Heap.To S H H'' :=
  ⟨fun l hl hd => (h'.upd l hl (h.dom l hd)).trans (h.upd l hl hd), fun l hd => h'.dom l (h.dom l hd)⟩
/-- What happened to cells that `H` does not have does not count. -/
theorem trans' (h : Heap.To S H H') (h' : Heap.To S' H' H'')
    (hs : ∀ l, S' l → S l ∨ Iris.Std.get? H l = none) : Heap.To S H H'' :=
  ⟨fun l hl hd => (h'.upd l (fun h => (hs l h).elim hl hd) (h.dom l hd)).trans (h.upd l hl hd),
   fun l hd => h'.dom l (h.dom l hd)⟩
theorem rep {F : Locs} {α β : Type} [Rep α β] {x : α} {y : β} (h : Heap.To S H H')
    (hr : H.rep F x y) (hd : F.Disj S) : H'.rep F x y :=
  ⟨Rep.frame (fun l hl => h.upd l (hd l hl) (hr.dom l hl)) hr.rel, fun l hl => h.dom l (hr.dom l hl)⟩
theorem has {F : Locs} (h : Heap.To S H H') (hr : H.Has F) : H'.Has F := fun l hl => h.dom l (hr l hl)
theorem rep₀ {F : Locs} {α β : Type} [Rep α β] {x : α} {y : β} (h : Heap.To .none H H')
    (hr : H.rep F x y) : H'.rep F x y := h.rep hr fun _ _ h => h
theorem from_ {F T : Locs} (h : Heap.To S H H') (hn : H'.From T F) : H.From T F := fun l hl =>
  (hn l hl).imp_right fun h' => by by_contra hc; exact h.dom l hc h'
theorem step (h : Heap.To S H H') (h' : Heap.To S' H' H'') (hs : H.From S S') : Heap.To S H H'' :=
  h.trans' h' hs
theorem at_ {α : Type} [Codec α] {a : Addr} {x : α} (h : Heap.To S H H') (hx : H.at α a x)
    (hd : ¬ S a.loc) : H'.at α a x :=
  (h.upd _ hd (by unfold Heap.at at hx; rw [hx]; exact Option.some_ne_none _)).trans hx
end Heap.To

theorem Heap.From.disj {H : Heap} {T F G : Locs} {α β : Type} [Rep α β] {x : α} {y : β} (hn : H.From T F)
    (hr : H.rep G x y) (hd : T.Disj G) : F.Disj G := fun l hf hg =>
  (hn l hf).elim (fun h => hd l h hg) fun h => hr.dom l hg h
theorem Heap.From.disjAt {H : Heap} {T F : Locs} {α : Type} [Codec α] {a : Addr} {x : α} (hn : H.From T F)
    (hx : H.at α a x) (hd : ¬ T a.loc) : F.Disj (.one a) := fun l hf hg => by
  cases hg
  exact (hn _ hf).elim hd fun h => by unfold Heap.at at hx; rw [hx] at h; cases h
/-- `F` was there at the start; kept through all steps. -/
def Heap.Had (H : Heap) (F : Locs) : Prop := H.Has F
theorem Heap.Had.disj {H : Heap} {T F G : Locs} (hG : H.Had G) (hn : H.From T F) (hd : T.Disj G) : F.Disj G :=
  fun l hf hg => (hn l hf).elim (fun h => hd l h hg) fun h => hG l hg h
theorem rep_nil {H : Heap} {α β : Type} [Codec β] [Rep α β] {a : Addr} (h : H.at (List β) a []) :
    H.rep (.one a) (Pion.Array.ofList [] : Pion.Array α) a :=
  ⟨⟨rfl, [], h, .nil, Nat.zero_le _⟩, by rintro l rfl; unfold Heap.at at h; rw [h]; exact Option.some_ne_none _⟩
theorem Heap.From.none {H : Heap} {T : Locs} : H.From T .none := fun _ h => h.elim
theorem Heap.From.self {H : Heap} {T : Locs} : H.From T T := fun _ h => .inl h

/-- The result `y` stands for `x`; cells in `S` may have been written, and `y` shares cells in
`T` at most. -/
structure Ok (S T : Locs) (H : Heap) {α β : Type} [Rep α β] (x : α) (y : β) (H' : Heap) : Prop where
  heap : Heap.To S H H'
  res : ∃ F, H'.rep F x y ∧ H.From T F

theorem Ok.plain {S : Locs} {H H' : Heap} {α : Type} [Plain α] {x y : α} (h : Heap.To S H H')
    (e : x = y) : Ok S .none H x y H' := ⟨h, .none, ⟨e, fun _ h => h.elim⟩, fun _ h => h.elim⟩

theorem Heap.put_to {H : Heap} {α : Type} [Codec α] {a : Addr} {x : α} : Heap.To (.one a) H (H.put a x) := by
  constructor
  · intro l hl _
    exact LawfulPartialMap.get?_insert_ne (fun h => hl h.symm)
  · intro l hl
    by_cases h : a.loc = l
    · unfold Heap.put; rw [LawfulPartialMap.get?_insert_eq h]; exact Option.some_ne_none _
    · unfold Heap.put; rw [LawfulPartialMap.get?_insert_ne h]; exact hl

theorem Heap.put_new {H : Heap} {α : Type} [Codec α] {a : Addr} {x : α}
    (hn : Iris.Std.get? H a.loc = none) : Heap.To .none H (H.put a x) :=
  Heap.To.refl.trans' Heap.put_to fun l hl => .inr (hl ▸ hn)

namespace Refines
variable {Γ : Ctx} {α α' β β' : Type} [Codec β] [Codec β'] {H : Heap}

theorem call {S T : Locs} [Rep α β] {r : Result α} {m : PionM β} {f : α → Result α'} {g : β → PionM β'}
    {Q : α' → β' → Heap → Prop} (h : Refines Γ H r m (Ok S T H))
    (hf : ∀ a b H' F, r = .ok a → Heap.To S H H' → H'.rep F a b → H.From T F →
      Refines Γ H' (f a) (g b) Q) : Refines Γ H (Aeneas.Std.bind r f) (m >>= g) Q :=
  bind h fun a b H' hr ⟨ht, F, hb, hF⟩ => hf a b H' F hr ht hb hF

/-- A call whose result has no heap part. -/
theorem callP {S T : Locs} [Plain β] {r : Result β} {m : PionM β} {f : β → Result α'} {g : β → PionM β'}
    {Q : α' → β' → Heap → Prop} (h : Refines Γ H r m (Ok S T H))
    (hf : ∀ a H', r = .ok a → Heap.To S H H' → Refines Γ H' (f a) (g a) Q) :
    Refines Γ H (Aeneas.Std.bind r f) (m >>= g) Q :=
  bind h fun a b H' hr ⟨ht, _, hb, _⟩ => by obtain rfl : a = b := hb.rel; exact hf a H' hr ht

theorem ite {c d : Prop} [Decidable c] [Decidable d] {r r' : Result α} {m m' : PionM β}
    {Q : α → β → Heap → Prop} (hc : c ↔ d) (h : c → Refines Γ H r m Q) (h' : ¬ c → Refines Γ H r' m' Q) :
    Refines Γ H (if c then r else r') (if d then m else m') Q := by
  by_cases hx : c
  · rw [if_pos hx, if_pos (hc.1 hx)]; exact h hx
  · rw [if_neg hx, if_neg (fun h => hx (hc.2 h))]; exact h' hx

variable [Rep α β] {F : Locs} {xs : Pion.Array α} {a : Addr}

theorem toArr (h : H.rep F xs a) : H.Arr (Rep.rel H fun l => F l ∧ l ≠ a.loc) a xs :=
  have ⟨_, ys, h1, h2, h3⟩ := h.rel
  ⟨ys, h1, h2, h3⟩

theorem len {f : Aeneas.Std.I32 → Result α'} {g : Aeneas.Std.I32 → PionM β'} {Q : α' → β' → Heap → Prop}
    (hx : H.rep F xs a) (h : ∀ n, Pion.Array.length xs = .ok n → Refines Γ H (f n) (g n) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.length xs) f) (Rt.Array.length β a >>= g) Q :=
  length (toArr hx) h

theorem at_ {i : Aeneas.Std.I32} {f : α → Result α'} {g : β → PionM β'} {Q : α' → β' → Heap → Prop}
    (hx : H.rep F xs a)
    (h : ∀ x y, Pion.Array.get xs i = .ok x → H.rep F x y → Refines Γ H (f x) (g y) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.get xs i) f) (Rt.Array.get β a i >>= g) Q :=
  get (toArr hx) fun x y e hr => h x y e ⟨Rep.mono (fun _ hl => hl.1) hr, hx.dom⟩

theorem atP {β : Type} [Codec β] [Plain β] {xs : Pion.Array β} {i : Aeneas.Std.I32} {f : β → Result α'}
    {g : β → PionM β'} {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a)
    (h : ∀ x, Pion.Array.get xs i = .ok x → Refines Γ H (f x) (g x) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.get xs i) f) (Rt.Array.get β a i >>= g) Q :=
  at_ hx fun x y e hr => by obtain rfl : x = y := hr.rel; exact h x e

/-- The same, where the two sides say the index in other words. -/
theorem atPe {β : Type} [Codec β] [Plain β] {xs : Pion.Array β} {i j : Aeneas.Std.I32} {f : β → Result α'}
    {g : β → PionM β'} {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a) (hi : i = j)
    (h : ∀ x, Pion.Array.get xs i = .ok x → Refines Γ H (f x) (g x) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.get xs i) f) (Rt.Array.get β a j >>= g) Q :=
  hi ▸ atP hx h

/-- `F`, with `G` as well: what an array holds after an element that lives in `G` came in. -/
theorem push_ {r : Result α'} {G : Locs} {x : α} {y : β} {g : Unit → PionM β'} {Q : α' → β' → Heap → Prop}
    (hx : H.rep F xs a) (hy : H.rep G x y) (hd : ¬ G a.loc)
    (h : ∀ H', Heap.To (.one a) H H' → H'.rep (F.or G) (Pion.Array.push xs x) a → Refines Γ H' r (g ()) Q) :
    Refines Γ H r (Rt.Array.push β a y >>= g) Q := by
  have hxs := toArr hx
  refine push (xs := xs) (R := Rep.rel H fun l => (F l ∨ G l) ∧ l ≠ a.loc) (x := x) ?_ ?_ ?_
  · obtain ⟨ys, h1, h2, h3⟩ := hxs
    exact ⟨ys, h1, h2.imp fun _ _ => Rep.mono fun l hl => ⟨.inl hl.1, hl.2⟩, h3⟩
  · exact Rep.mono (fun l hl => ⟨.inr hl, fun e => hd (e ▸ hl)⟩) hy.rel
  · rintro ys ⟨zs, h1, h2, h3⟩
    refine h _ Heap.put_to ⟨⟨.inl hx.rel.1, zs, h1, h2.imp fun _ _ => Rep.frame ?_, h3⟩, ?_⟩
    · intro l hl; exact LawfulPartialMap.get?_insert_ne hl.2.symm
    · rintro l (hl | hl)
      · exact Heap.put_to.dom l (hx.dom l hl)
      · exact Heap.put_to.dom l (hy.dom l hl)

theorem set_ {G : Locs} {i : Aeneas.Std.I32} {x : α} {y : β} {f : Pion.Array α → Result α'} {g : Unit → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a) (hy : H.rep G x y) (hd : ¬ G a.loc)
    (h : ∀ xs' H', Pion.Array.set xs i x = .ok xs' → Heap.To (.one a) H H' → H'.rep (F.or G) xs' a →
      Refines Γ H' (f xs') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.set xs i x) f) (Rt.Array.set β a i y >>= g) Q := by
  refine set (xs := xs) (R := Rep.rel H fun l => (F l ∨ G l) ∧ l ≠ a.loc) (x := x) ?_ ?_ ?_
  · obtain ⟨ys, h1, h2, h3⟩ := toArr hx
    exact ⟨ys, h1, h2.imp fun _ _ => Rep.mono fun l hl => ⟨.inl hl.1, hl.2⟩, h3⟩
  · exact Rep.mono (fun l hl => ⟨.inr hl, fun e => hd (e ▸ hl)⟩) hy.rel
  · rintro xs' ys he ⟨zs, h1, h2, h3⟩
    refine h _ _ he Heap.put_to ⟨⟨.inl hx.rel.1, zs, h1, h2.imp fun _ _ => Rep.frame ?_, h3⟩, ?_⟩
    · intro l hl; exact LawfulPartialMap.get?_insert_ne hl.2.symm
    · rintro l (hl | hl)
      · exact Heap.put_to.dom l (hx.dom l hl)
      · exact Heap.put_to.dom l (hy.dom l hl)

/-- Elements without heap parts leave the cells of the array as they are. -/
theorem rep_or {β : Type} [Codec β] [Plain β] {xs : Pion.Array β} (hr : H.rep (F.or .none) xs a) : H.rep F xs a :=
  have e : F.or .none = F := by funext l; simp [Locs.or, Locs.none]
  e ▸ hr

theorem pushP {β : Type} [Codec β] [Plain β] {xs : Pion.Array β} {r : Result α'} {x : β} {g : Unit → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a)
    (h : ∀ H', Heap.To (.one a) H H' → H'.rep F (Pion.Array.push xs x) a → Refines Γ H' r (g ()) Q) :
    Refines Γ H r (Rt.Array.push β a x >>= g) Q :=
  push_ hx (G := .none) (x := x) ⟨rfl, fun _ h => h.elim⟩ (fun h => h) fun H' h1 h2 => h H' h1 (rep_or h2)

theorem setP {β : Type} [Codec β] [Plain β] {xs : Pion.Array β} {i : Aeneas.Std.I32} {x : β}
    {f : Pion.Array β → Result α'} {g : Unit → PionM β'} {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a)
    (h : ∀ xs' H', Pion.Array.set xs i x = .ok xs' → Heap.To (.one a) H H' → H'.rep F xs' a →
      Refines Γ H' (f xs') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.set xs i x) f) (Rt.Array.set β a i x >>= g) Q :=
  set_ hx (G := .none) (x := x) ⟨rfl, fun _ h => h.elim⟩ (fun h => h) fun xs' H' e h1 h2 => h xs' H' e h1 (rep_or h2)

/-- A new array of elements without heap parts. -/
theorem litP {β : Type} [Codec β] [Plain β] {ys : List β} {r : Result α'} {g : Addr → PionM β'}
    {Q : α' → β' → Heap → Prop} (hl : ys.length ≤ Rt.maxLen)
    (h : ∀ a H', H.From .none (.one a) → Heap.To .none H H' → H'.rep (.one a) (Pion.Array.ofList ys) a → Refines Γ H' r (g a) Q) :
    Refines Γ H r (Rt.Array.lit β ys >>= g) Q := by
  refine alloc fun a hn => h a _ (fun l hl => .inr (hl ▸ hn)) (Heap.put_new hn) ⟨⟨rfl, ys, Heap.at_put_same, ?_, hl⟩, ?_⟩
  · exact List.forall₂_same.2 fun _ _ => rfl
  · rintro l rfl
    unfold Heap.put; rw [LawfulPartialMap.get?_insert_eq rfl]; exact Option.some_ne_none _

theorem makeP {β : Type} [Codec β] [Plain β] {n : Aeneas.Std.I32} {x : β} {r : Result α'} {g : Addr → PionM β'}
    {Q : α' → β' → Heap → Prop}
    (h : ∀ a H', H.From .none (.one a) → Heap.To .none H H' → H'.rep (.one a) (Pion.Array.make n x) a → Refines Γ H' r (g a) Q) :
    Refines Γ H r (Rt.Array.make β n x >>= g) Q := by
  unfold Rt.Array.make Rt.fits
  split
  next hf => simp only [pionM_pure_bind]; exact litP hf h
  · simp only [panic_bind]; exact panic

omit [Rep α β] in
theorem storeT {r : Result α} {a : Addr} {x0 x : β} {g : Unit → PionM β'} {Q : α → β' → Heap → Prop}
    (hx : H.at β a x0) (h : ∀ H', Heap.To (.one a) H H' → H'.at β a x → Refines Γ H' r (g ()) Q) :
    Refines Γ H r (Rt.store β a x >>= g) Q := store hx (h _ Heap.put_to Heap.at_put_same)

/-- A new empty array. -/
theorem litNil {β : Type} [Codec β] {r : Result α'} {g : Addr → PionM β'} {Q : α' → β' → Heap → Prop}
    (h : ∀ a H', H.From .none (.one a) → Heap.To .none H H' → H'.at (List β) a [] → Refines Γ H' r (g a) Q) :
    Refines Γ H r (Rt.Array.lit β [] >>= g) Q :=
  alloc fun a hn => h a _ (fun l hl => .inr (hl ▸ hn)) (Heap.put_new hn) Heap.at_put_same

theorem allocT {β : Type} [Codec β] {x : β} {r : Result α'} {g : Addr → PionM β'} {Q : α' → β' → Heap → Prop}
    (h : ∀ a H', H.From .none (.one a) → Heap.To .none H H' → H'.at β a x → Refines Γ H' r (g a) Q) :
    Refines Γ H r (Rt.alloc β x >>= g) Q :=
  alloc fun a hn => h a _ (fun l hl => .inr (hl ▸ hn)) (Heap.put_new hn) Heap.at_put_same

theorem copyP {β : Type} [Codec β] [Plain β] {xs : Pion.Array β} {r : Result α'} {g : Addr → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a)
    (h : ∀ b H', H.From .none (.one b) → Heap.To .none H H' → H'.rep (.one b) (Pion.Array.copy xs) b → Refines Γ H' r (g b) Q) :
    Refines Γ H r (Rt.Array.copy β a >>= g) Q := by
  obtain ⟨_, ys, h1, h2, h3⟩ := hx.rel
  have e : xs.val = ys := List.forall₂_eq_eq_eq ▸ h2
  unfold Rt.Array.copy
  rw [pionM_bind_assoc]
  refine load h1 (litP h3 fun b H' x1 x2 x3 => h b H' x1 x2 ?_)
  subst e; exact x3

theorem popP {β : Type} [Codec β] [Plain β] {xs : Pion.Array β} {r : Result α'} {g : Option β → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.rep F xs a)
    (h : ∀ H', Heap.To (.one a) H H' → H'.rep F (Pion.Array.pop xs).2 a → Refines Γ H' r (g (Pion.Array.pop xs).1) Q) :
    Refines Γ H r (Rt.Array.pop β a >>= g) Q := by
  obtain ⟨h0, ys, h1, h2, h3⟩ := hx.rel
  obtain rfl : xs.val = ys := List.forall₂_eq_eq_eq ▸ h2
  unfold Rt.Array.pop
  rw [pionM_bind_assoc]
  refine load h1 ?_
  cases hl : xs.val.getLast? with
  | none =>
    simp only [pionM_pure_bind]
    have h := h H Heap.To.refl
    have e : (Pion.Array.pop xs).2 = xs := by
      have : xs.val = [] := List.getLast?_eq_none_iff.1 hl
      cases xs; simp_all [Pion.Array.pop]
    have e' : (Pion.Array.pop xs).1 = none := hl
    rw [e, e'] at h
    exact h hx
  | some x =>
    simp only [pionM_bind_assoc, pionM_pure_bind]
    refine storeT h1 fun H' t1 t2 => ?_
    have h := h H' t1 ⟨⟨h0, _, t2, List.forall₂_same.2 fun _ _ => rfl, ?_⟩, fun l hl => t1.dom l (hx.dom l hl)⟩
    · have e' : (Pion.Array.pop xs).1 = some x := hl
      rw [e'] at h; exact h
    · rw [List.length_dropLast]; omega

end Refines
end PionLean.Sem
