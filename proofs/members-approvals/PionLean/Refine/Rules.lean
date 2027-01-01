import PionLean.Refine.Triple
/-! Rules that step a model in `Result` and an extracted function together. -/

namespace PionLean.Sem
open Iris.Std
open Aeneas.Data.Coinductive
open Aeneas.Std (Result ControlFlow)

theorem rbind_ok {α : Type} {β : Type} (a : α) (f : α → Result β) : Aeneas.Std.bind (.ok a) f = f a :=
  Aeneas.Std.bind_tc_ok a f

theorem Heap.at_put_same {H : Heap} {α : Type} [Codec α] {a : Addr} {x : α} : (H.put a x).at α a x :=
  LawfulPartialMap.get?_insert_eq rfl
theorem Heap.at_put_ne {H : Heap} {α β : Type} [Codec α] [Codec β] {a b : Addr} {x : α} {y : β}
    (h : a.loc ≠ b.loc) (hy : H.at β b y) : (H.put a x).at β b y :=
  (LawfulPartialMap.get?_insert_ne h).trans hy
theorem Heap.at_fresh {H : Heap} {β : Type} [Codec β] {a b : Addr} {y : β}
    (hn : Iris.Std.get? H a.loc = none) (hy : H.at β b y) : a.loc ≠ b.loc := by
  intro h; unfold Heap.at at hy; rw [← h, hn] at hy; cases hy
theorem Heap.at_inj {H : Heap} {β : Type} [Codec β] {b : Addr} {x y : β}
    (hx : H.at β b x) (hy : H.at β b y) : x = y :=
  Codec.encode_inj (Option.some.inj (hx.symm.trans hy))

/-- The cells of `H` are in `H'` with the same content. -/
def Heap.Le (H H' : Heap) : Prop := ∀ l v, Iris.Std.get? H l = some v → Iris.Std.get? H' l = some v
theorem Heap.Le.refl (H : Heap) : H.Le H := fun _ _ h => h
theorem Heap.Le.trans {A B C : Heap} (h : A.Le B) (h' : B.Le C) : A.Le C := fun l v hv => h' l v (h l v hv)
theorem Heap.Le.at {H H' : Heap} (h : H.Le H') {α : Type} [Codec α] {a : Addr} {x : α}
    (hx : H.at α a x) : H'.at α a x := h _ _ hx
theorem Heap.Le.fresh {H : Heap} {α : Type} [Codec α] {a : Addr} {x : α}
    (hn : Iris.Std.get? H a.loc = none) : H.Le (H.put a x) := by
  intro l v h
  refine (LawfulPartialMap.get?_insert_ne ?_).trans h
  intro he; rw [← he, hn] at h; cases h

theorem codec_retOk {α : Type} (enc : α → Val) (dec : Val → Option α) (law : ∀ x, dec (enc x) = some x) :
    Nonempty (Codec α) := ⟨{ encode := enc, decode := dec, decode_encode := law }⟩

instance {α β : Type} [Codec α] [Codec β] : Codec (MProd α β) where
  encode p := Codec.encode (p.1, p.2)
  decode v := (Codec.decode (α := α × β) v).map fun p => ⟨p.1, p.2⟩
  decode_encode p := by simp [Codec.decode_encode]
instance {α : Type} [Codec α] : Codec (ForInStep α) where
  encode | .yield a => Codec.encode (Sum.inl a : α ⊕ α) | .done a => Codec.encode (Sum.inr a : α ⊕ α)
  decode v := (Codec.decode (α := α ⊕ α) v).map fun | .inl a => .yield a | .inr a => .done a
  decode_encode x := by cases x <;> simp [Codec.decode_encode]

/-- The array at `a` holds, element by element, what `R` relates to `xs`. -/
def Heap.Arr (H : Heap) {α β : Type} [Codec β] (R : α → β → Prop) (a : Addr) (xs : Pion.Array α) : Prop :=
  ∃ ys : List β, H.at (List β) a ys ∧ List.Forall₂ R xs.val ys ∧ ys.length ≤ Rt.maxLen

theorem forall₂_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    {x : α} {y : β} (hR : R x y) : ∀ k, List.Forall₂ R (xs.set k x) (ys.set k y) := by
  induction h with
  | nil => intro k; simp
  | cons h t ih => intro k; cases k with
    | zero => exact .cons hR t
    | succ k => exact .cons h (ih k)

namespace Refines
variable {Γ : Ctx} {α α' β β' : Type} [Codec β] [Codec β'] {H : Heap}

theorem ret {a : α} {b : β} {Q : α → β → Heap → Prop} (h : Q a b H) : Refines Γ H (.ok a) (pure b) Q :=
  Triple.ret ⟨a, rfl, h⟩

theorem panic {r : Result α} {s : String} {Q : α → β → Heap → Prop} : Refines Γ H r (panicM s) Q :=
  Triple.panic

theorem mono {r : Result α} {m : PionM β} {Q Q' : α → β → Heap → Prop} (h : Refines Γ H r m Q)
    (hq : ∀ a b H', Q a b H' → Q' a b H') : Refines Γ H r m Q' :=
  Triple.mono h fun _ _ ⟨a, hr, h⟩ => ⟨a, hr, hq _ _ _ h⟩

theorem bind {r : Result α} {m : PionM β} {f : α → Result α'} {g : β → PionM β'}
    {Q' : α → β → Heap → Prop} {Q : α' → β' → Heap → Prop} (h : Refines Γ H r m Q')
    (hf : ∀ a b H', r = .ok a → Q' a b H' → Refines Γ H' (f a) (g b) Q) :
    Refines Γ H (Aeneas.Std.bind r f) (m >>= g) Q := by
  refine Triple.bind h ?_
  rintro b H' ⟨a, rfl, hq⟩
  exact (rbind_ok a f).symm ▸ hf a b H' rfl hq

/-- A step of the program that the model does not have. -/
theorem step {r : Result α} {m : PionM β} {g : β → PionM β'} {Q' : β → Heap → Prop}
    {Q : α → β' → Heap → Prop} (h : Triple Γ m H Q') (hf : ∀ b H', Q' b H' → Refines Γ H' r (g b) Q) :
    Refines Γ H r (m >>= g) Q := Triple.bind h hf

theorem load {r : Result α} {a : Addr} {x : β} {g : β → PionM β'} {Q : α → β' → Heap → Prop}
    (hx : H.at β a x) (h : Refines Γ H r (g x) Q) : Refines Γ H r (Rt.load β a >>= g) Q :=
  step (Q' := fun b H' => b = x ∧ H' = H) (Triple.load hx ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h)

theorem store {r : Result α} {a : Addr} {x0 x : β} {g : Unit → PionM β'} {Q : α → β' → Heap → Prop}
    (hx : H.at β a x0) (h : Refines Γ (H.put a x) r (g ()) Q) : Refines Γ H r (Rt.store β a x >>= g) Q :=
  step (Q' := fun _ H' => H' = H.put a x) (Triple.store hx ⟨x0, rfl⟩ rfl) (by rintro _ _ rfl; exact h)

theorem alloc {r : Result α} {x : β} {g : Addr → PionM β'} {Q : α → β' → Heap → Prop}
    (h : ∀ a, Iris.Std.get? H a.loc = none → Refines Γ (H.put a x) r (g a) Q) :
    Refines Γ H r (Rt.alloc β x >>= g) Q :=
  step (Q' := fun a H' => Iris.Std.get? H a.loc = none ∧ H' = H.put a x)
    (Triple.alloc fun _ hn => ⟨hn, rfl⟩) (by rintro a _ ⟨hn, rfl⟩; exact h a hn)

theorem len_eq {n : Nat} (h : n ≤ Rt.maxLen) : Pion.lengthOf n = .ok (Rt.len n) := by
  have h' : n ≤ 2147483647 := by unfold Rt.maxLen at h; omega
  unfold Pion.lengthOf Rt.len
  rw [dif_pos h']
  congr 1

variable {R : α → β → Prop}

theorem length {xs : Pion.Array α} {a : Addr} {f : Aeneas.Std.I32 → Result α'} {g : Aeneas.Std.I32 → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.Arr R a xs)
    (h : ∀ n, Pion.Array.length xs = .ok n → Refines Γ H (f n) (g n) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.length xs) f) (Rt.Array.length β a >>= g) Q := by
  obtain ⟨ys, hy, hr, hl⟩ := hx
  have he : Pion.Array.length xs = .ok (Rt.len ys.length) := by
    unfold Pion.Array.length; rw [hr.length_eq]; exact len_eq hl
  have h := h _ he
  rw [he]
  unfold Rt.Array.length
  simp only [rbind_ok, pionM_bind_assoc, pionM_pure_bind]
  exact load hy h

theorem get {xs : Pion.Array α} {a : Addr} {i : Aeneas.Std.I32} {f : α → Result α'} {g : β → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.Arr R a xs)
    (h : ∀ x y, Pion.Array.get xs i = .ok x → R x y → Refines Γ H (f x) (g y) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.get xs i) f) (Rt.Array.get β a i >>= g) Q := by
  obtain ⟨ys, hy, hr, hl⟩ := hx
  unfold Rt.Array.get
  rw [pionM_bind_assoc]
  refine load hy ?_
  unfold Rt.nth Rt.index
  by_cases hi : 0 ≤ i.val ∧ i.val < ys.length
  · have hk : i.val.toNat < ys.length := by omega
    have hk' : i.val.toNat < xs.val.length := by rw [hr.length_eq]; exact hk
    have he : Pion.Array.get xs i = .ok xs.val[i.val.toNat] := by
      unfold Pion.Array.get Pion.listGet
      rw [dif_pos (by simp only [Pion.inBounds]; rw [hr.length_eq]; exact hi)]; rfl
    rw [he]
    simp only [if_pos hi, pionM_pure_bind, List.getElem?_eq_getElem hk, rbind_ok]
    exact h _ _ he (hr.get hk' hk)
  · simp only [if_neg hi, Rt.oob, panic_bind]
    exact panic

theorem push {r : Result α'} {xs : Pion.Array α} {a : Addr} {x : α} {y : β} {g : Unit → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.Arr R a xs) (hR : R x y)
    (h : ∀ ys : List β, Heap.Arr (H.put a ys) R a (Pion.Array.push xs x) → Refines Γ (H.put a ys) r (g ()) Q) :
    Refines Γ H r (Rt.Array.push β a y >>= g) Q := by
  obtain ⟨ys, hy, hr, hl⟩ := hx
  unfold Rt.Array.push
  simp only [pionM_bind_assoc]
  refine load hy ?_
  unfold Rt.fits
  split
  next hf =>
    rw [pionM_pure_bind]
    exact store hy (h _ ⟨_, Heap.at_put_same, by
      simpa [Pion.Array.push] using List.rel_append hr (List.Forall₂.cons hR .nil), hf⟩)
  · rw [panic_bind]; exact panic

theorem set {xs : Pion.Array α} {a : Addr} {i : Aeneas.Std.I32} {x : α} {y : β}
    {f : Pion.Array α → Result α'} {g : Unit → PionM β'}
    {Q : α' → β' → Heap → Prop} (hx : H.Arr R a xs) (hR : R x y)
    (h : ∀ xs' (ys : List β), Pion.Array.set xs i x = .ok xs' → Heap.Arr (H.put a ys) R a xs' →
      Refines Γ (H.put a ys) (f xs') (g ()) Q) :
    Refines Γ H (Aeneas.Std.bind (Pion.Array.set xs i x) f) (Rt.Array.set β a i y >>= g) Q := by
  obtain ⟨ys, hy, hr, hl⟩ := hx
  unfold Rt.Array.set
  simp only [pionM_bind_assoc]
  refine load hy ?_
  unfold Rt.index
  by_cases hi : 0 ≤ i.val ∧ i.val < ys.length
  · have he : Pion.Array.set xs i x = .ok ⟨xs.val.set i.val.toNat x⟩ := by
      unfold Pion.Array.set Pion.listSet
      rw [if_pos (by simp only [Pion.inBounds]; rw [hr.length_eq]; exact hi)]; simp only [rbind_ok]
    rw [he]
    simp only [if_pos hi, pionM_pure_bind, rbind_ok]
    refine store hy (h _ _ he ⟨_, Heap.at_put_same, ?_, by simpa using hl⟩)
    exact forall₂_set hr hR _
  · simp only [if_neg hi, Rt.oob, panic_bind]
    exact panic

theorem forever {σ τ : Type} [Codec τ] {body : σ → Result (ControlFlow σ α)}
    {f : Unit → τ → PionM (ForInStep τ)} {Q : α → τ → Heap → Prop} (I : σ → τ → Heap → Prop)
    {s : σ} {t : τ} (h : I s t H)
    (hs : ∀ s t H, I s t H → Refines Γ H (body s) (f () t) fun r q H' => match r, q with
      | .cont s', .yield t' => I s' t' H'
      | .done y, .done t' => Q y t' H'
      | _, _ => False) :
    Refines Γ H (Aeneas.Std.loop body s) (forIn forever t f) Q := by
  show Triple Γ (loopM (fun s => (f () s).bind _) t) H _
  refine Triple.loop (fun t H => ∃ s', Aeneas.Std.loop body s = Aeneas.Std.loop body s' ∧ I s' t H) ?_ ⟨s, rfl, h⟩
  rintro t H ⟨s', he, hi⟩
  refine Triple.bind (hs s' t H hi) ?_
  rintro q H' ⟨r, hr, hq⟩
  rw [Aeneas.Std.loop.eq_1 body s', hr, rbind_ok] at he
  cases r <;> cases q <;> simp only [] at hq
  · exact Triple.ret ⟨_, he, hq⟩
  · exact Triple.ret ⟨_, he, hq⟩

end Refines
end PionLean.Sem
