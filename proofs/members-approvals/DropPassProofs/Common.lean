import PionLean
import PionLean.Sem.Rt
import Models.MembersApprovals

/-!
Shared proof helpers for `droppass_profile4` formal verification:
wrapping integer bounds, `Pion.Array` lookup/push/length helpers, `Rt.eq` equivalences,
`loop_step_cont`/`loop_step_done`, and loop specifications for `p4k_str_in_list`,
`p4k_find_member_index`, `p4k_find_pin_index`, `p4k_count_owners`, and
`p4k_migrated_member_exists`.
-/
open Aeneas
open Aeneas.Std hiding Str
open Result ControlFlow Pion «WP»
open PionLean.Sem
open droppass_profile4

noncomputable section
set_option maxRecDepth 20000

namespace DropPassProofs

theorem b_ok {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← (ok x : Result α); f y) = f x := by simp

theorem b_ok2 {α₁ α₂ β : Type} (x₁ : α₁) (x₂ : α₂) (f : α₁ → α₂ → Result β) :
    (do let (a₁, a₂) ← (ok (x₁, x₂) : Result (α₁ × α₂)); f a₁ a₂) = f x₁ x₂ := by simp

theorem b_ok3 {α₁ α₂ α₃ β : Type} (x₁ : α₁) (x₂ : α₂) (x₃ : α₃) (f : α₁ → α₂ → α₃ → Result β) :
    (do let (a₁, a₂, a₃) ← (ok (x₁, x₂, x₃) : Result (α₁ × α₂ × α₃)); f a₁ a₂ a₃) = f x₁ x₂ x₃ := by simp

theorem b_ok4 {α₁ α₂ α₃ α₄ β : Type} (x₁ : α₁) (x₂ : α₂) (x₃ : α₃) (x₄ : α₄)
    (f : α₁ → α₂ → α₃ → α₄ → Result β) :
    (do let (a₁, a₂, a₃, a₄) ← (ok (x₁, x₂, x₃, x₄) : Result (α₁ × α₂ × α₃ × α₄)); f a₁ a₂ a₃ a₄) =
      f x₁ x₂ x₃ x₄ := by simp

theorem b_ok7 {α₁ α₂ α₃ α₄ α₅ α₆ α₇ β : Type}
    (x₁ : α₁) (x₂ : α₂) (x₃ : α₃) (x₄ : α₄) (x₅ : α₅) (x₆ : α₆) (x₇ : α₇)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Result β) :
    (do let (a₁, a₂, a₃, a₄, a₅, a₆, a₇) ←
        (ok (x₁, x₂, x₃, x₄, x₅, x₆, x₇) : Result (α₁ × α₂ × α₃ × α₄ × α₅ × α₆ × α₇));
        f a₁ a₂ a₃ a₄ a₅ a₆ a₇) =
      f x₁ x₂ x₃ x₄ x₅ x₆ x₇ := by simp

theorem b_ok8 {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ β : Type}
    (x₁ : α₁) (x₂ : α₂) (x₃ : α₃) (x₄ : α₄) (x₅ : α₅) (x₆ : α₆) (x₇ : α₇) (x₈ : α₈)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → Result β) :
    (do let (a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈) ←
        (ok (x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈) : Result (α₁ × α₂ × α₃ × α₄ × α₅ × α₆ × α₇ × α₈));
        f a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) =
      f x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ := by simp

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simpa using h

theorem ok_err_ne_ok {α β : Type} {e : β} {x : α}
    (h : (ok (Pion.Res.Err e : Pion.Res α β) : Result (Pion.Res α β)) = ok (.Ok x)) : False := by
  have := ok_inj h; cases this

theorem ok_ok_inj {α β : Type} {x y : α}
    (h : (ok (Pion.Res.Ok x : Pion.Res α β) : Result (Pion.Res α β)) = ok (.Ok y)) : x = y := by
  have := ok_inj h; injection this

theorem bind_eq_ok {α β : Type} {t : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← t; f x) = ok y) : ∃ x, t = ok x ∧ f x = ok y := by
  cases t with
  | ret x => rw [b_ok] at h; exact ⟨x, rfl, h⟩
  | div =>
    have h1 : (Result.div : Result β) = ok y := by simpa using h
    have h2 := congrArg Result.match h1
    simp at h2
  | vis i k =>
    have h1 : Result.vis i (fun o => do let x ← k o; f x) = ok y := by simpa using h
    have h2 := congrArg Result.match h1
    simp at h2

theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do
        let r ← body x
        match r with
        | .cont x' => Aeneas.Std.loop body x'
        | .done y => ok y) := by
  conv => lhs; unfold Aeneas.Std.loop
  rfl

theorem loop_step_cont {α β : Type} {body : α → Result (ControlFlow α β)} {x x' : α}
    (hb : body x = ok (.cont x')) :
    Aeneas.Std.loop body x = Aeneas.Std.loop body x' := by
  rw [loop_unfold, hb, b_ok]

theorem loop_step_done {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β}
    (hb : body x = ok (.done y)) :
    Aeneas.Std.loop body x = ok y := by
  rw [loop_unfold, hb, b_ok]

theorem i32_ext {a b : Std.I32} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toInt_eq h

theorem u64_ext {a b : Std.U64} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

theorem i32_add_val (a b : Std.I32) (h0 : -2147483648 ≤ a.val + b.val)
    (h1 : a.val + b.val ≤ 2147483647) : (Pion.I32.add a b).val = a.val + b.val := by
  have e : (Pion.I32.add a b).bv = a.bv + b.bv := by simp
  have e2 : (Pion.I32.add a b).val = (a.bv + b.bv).toInt := by rw [← e]; rfl
  rw [e2, BitVec.toInt_add]
  have ea : a.bv.toInt = a.val := rfl
  have eb : b.bv.toInt = b.val := rfl
  rw [ea, eb]
  exact Int.bmod_eq_of_le_mul_two (by norm_num; omega) (by norm_num; omega)

theorem u64_add_val (a b : Std.U64) (h : a.val + b.val < 2 ^ 64) :
    (Pion.U64.add a b).val = a.val + b.val := by
  have e : (Pion.U64.add a b).bv = a.bv + b.bv := by simp
  have e2 : (Pion.U64.add a b).val = (a.bv + b.bv).toNat := by rw [← e]; rfl
  rw [e2, BitVec.toNat_add]
  have ea : a.bv.toNat = a.val := rfl
  have eb : b.bv.toNat = b.val := rfl
  rw [ea, eb]
  exact Nat.mod_eq_of_lt h

theorem u64_sub_val (a b : Std.U64) (h : b.val ≤ a.val) :
    (Pion.U64.sub a b).val = a.val - b.val := by
  have e : (Pion.U64.sub a b).bv = a.bv - b.bv := by simp
  have e2 : (Pion.U64.sub a b).val = (a.bv - b.bv).toNat := by rw [← e]; rfl
  rw [e2, BitVec.toNat_sub_of_le (by show b.bv.toNat ≤ a.bv.toNat; exact h)]
  rfl

theorem arr_len_eq {α : Type} (a : Pion.Array α) (h : a.val.length ≤ 2147483647) :
    ∃ n : Std.I32, n.val = a.val.length ∧ a.length = ok n := by
  refine ⟨Std.I32.ofIntCore a.val.length
    ⟨by simp [IScalarTy.numBits], by simp [IScalarTy.numBits]; omega⟩, ?_, ?_⟩
  · simp
  · simp [Pion.Array.length, lengthOf, h]

theorem arr_get_eq {α : Type} (a : Pion.Array α) (i : Std.I32) (h0 : 0 ≤ i.val)
    (h1 : i.val < a.val.length) : a.get i = ok (a.val[i.val.toNat]'(by omega)) := by
  simp [Pion.Array.get, listGet, h0, h1]

theorem rt_eq_true_iff {α : Type} [PionLean.Sem.Codec α] (a b : α) :
    Rt.eq a b = true ↔ a = b := PionLean.Sem.Rt.eq_iff a b

theorem rt_eq_false_iff {α : Type} [PionLean.Sem.Codec α] (a b : α) :
    Rt.eq a b = false ↔ a ≠ b := by
  constructor
  · intro hf heq
    have ht : Rt.eq a b = true := (rt_eq_true_iff a b).2 heq
    rw [ht] at hf; cases hf
  · intro hne
    cases h : Rt.eq a b
    · rfl
    · exact absurd ((rt_eq_true_iff a b).1 h) hne

theorem rt_eq_self {α : Type} [PionLean.Sem.Codec α] (a : α) : Rt.eq a a = true :=
  (rt_eq_true_iff a a).2 rfl

-- 1. `p4k_str_in_list`
theorem str_in_list_loop_spec (n : I32) (xs : Pion.Array Str) (target : Str)
    (hn : n.val = xs.val.length) (hlen : xs.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      p4k_str_in_list_loop0 n xs target i =
        ok (if (xs.val.drop i.val.toNat).any (fun s => Rt.eq s target) then .inl true else .inr n) := by
  intro k
  induction k with
  | zero =>
    intro i hi0 hle hk
    have hieq : i = n := i32_ext (by omega)
    subst hieq
    have hb : p4k_str_in_list_loop0.body i xs target i = ok (.done (.inr i)) := by
      unfold p4k_str_in_list_loop0.body
      have hlt : ¬ (i < i) := by intro h; have : i.val < i.val := h; omega
      rw [ite_eq_right hlt]
    have hdrop : xs.val.drop i.val.toNat = [] := List.drop_eq_nil_of_le (by omega)
    unfold p4k_str_in_list_loop0
    rw [loop_step_done hb]; simp [hdrop]
  | succ k ih =>
    intro i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < xs.val.length := by omega
    have hdrop_cons : xs.val.drop i.val.toNat = xs.val[i.val.toNat] :: xs.val.drop (i.val.toNat + 1) :=
      List.drop_eq_getElem_cons hi_lt
    cases hEq : Rt.eq xs.val[i.val.toNat] target
    · have hb : p4k_str_in_list_loop0.body n xs target i = ok (.cont (Pion.I32.add i 1#i32)) := by
        unfold p4k_str_in_list_loop0.body
        rw [ite_eq_left hlt, arr_get_eq xs i hi0 (by omega), b_ok, hEq]
        simp
      have h1v : (1#i32 : I32).val = 1 := by simp
      have ha : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
      have hrec := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
      have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
      rw [htoNat] at hrec
      unfold p4k_str_in_list_loop0 at hrec ⊢
      rw [loop_step_cont hb, hrec, hdrop_cons, List.any_cons, hEq, Bool.false_or]
    · have hb : p4k_str_in_list_loop0.body n xs target i = ok (.done (.inl true)) := by
        unfold p4k_str_in_list_loop0.body
        rw [ite_eq_left hlt, arr_get_eq xs i hi0 (by omega), b_ok, hEq]
        simp
      unfold p4k_str_in_list_loop0
      rw [loop_step_done hb, hdrop_cons, List.any_cons, hEq, Bool.true_or]; rfl

theorem p4k_str_in_list_eq (xs : Pion.Array Str) (target : Str)
    (hlen : xs.val.length ≤ 2147483647) :
    p4k_str_in_list xs target = ok (xs.val.any (fun s => Rt.eq s target)) := by
  unfold p4k_str_in_list
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq xs hlen
  rw [hlen_eq, b_ok]
  have h0v : (0#i32 : I32).val = 0 := by simp
  have hloop := str_in_list_loop_spec n xs target hn hlen xs.val.length 0#i32
    (by omega) (by omega) (by omega)
  dsimp only
  rw [hloop, b_ok]
  have hdrop0 : xs.val.drop (0#i32 : I32).val.toNat = xs.val := by simp
  rw [hdrop0]
  cases xs.val.any (fun s => Rt.eq s target) <;> rfl

-- 2. `p4k_find_member_index`
theorem find_member_index_loop_spec (n : I32) (members : Pion.Array KernelMember) (sub : Str)
    (hn : n.val = members.val.length) (hlen : members.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      ∃ res, p4k_find_member_index_loop0 n members sub i = ok res ∧
        (match res with
         | .inl idx => 0 ≤ idx.val ∧ idx.val < members.val.length ∧
             i.val ≤ idx.val ∧ ∀ (hlt : idx.val.toNat < members.val.length), (members.val[idx.val.toNat]'hlt).sub = sub
         | .inr _ => ∀ j, i.val.toNat ≤ j → (hj : j < members.val.length) →
             (members.val[j]'hj).sub ≠ sub) := by
  intro k
  induction k with
  | zero =>
    intro i hi0 hle hk
    have hb : p4k_find_member_index_loop0.body n members sub i = ok (.done (.inr i)) := by
      unfold p4k_find_member_index_loop0.body
      have hlt : ¬ (i < n) := by intro h; have : i.val < n.val := h; omega
      rw [ite_eq_right hlt]
    unfold p4k_find_member_index_loop0
    rw [loop_step_done hb]
    exact ⟨.inr i, rfl, fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < members.val.length := by omega
    cases hEq : Rt.eq members.val[i.val.toNat].sub sub
    · have hb : p4k_find_member_index_loop0.body n members sub i = ok (.cont (Pion.I32.add i 1#i32)) := by
        unfold p4k_find_member_index_loop0.body
        rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hEq]
        simp
      have h1v : (1#i32 : I32).val = 1 := by simp
      have ha : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
      obtain ⟨res, hres, hspec⟩ := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
      unfold p4k_find_member_index_loop0 at hres ⊢
      rw [loop_step_cont hb, hres]
      refine ⟨res, rfl, ?_⟩
      cases res with
      | inl idx =>
        obtain ⟨h1, h2, h3, h4⟩ := hspec
        exact ⟨h1, h2, by omega, h4⟩
      | inr _ =>
        intro j hj1 hj2
        by_cases hjeq : j = i.val.toNat
        · subst hjeq; exact (rt_eq_false_iff _ _).1 hEq
        · exact hspec j (by omega) hj2
    · have hb : p4k_find_member_index_loop0.body n members sub i = ok (.done (.inl i)) := by
        unfold p4k_find_member_index_loop0.body
        rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hEq]
        simp
      unfold p4k_find_member_index_loop0
      rw [loop_step_done hb]
      exact ⟨.inl i, rfl, hi0, by omega, le_refl _, fun _ => (rt_eq_true_iff _ _).1 hEq⟩

theorem p4k_find_member_index_spec (members : Pion.Array KernelMember) (sub : Str)
    (hlen : members.val.length ≤ 2147483647) :
    ∃ idx : I32, p4k_find_member_index members sub = ok idx ∧
      (if 0 ≤ idx.val then
        idx.val < members.val.length ∧ ∀ (hlt : idx.val.toNat < members.val.length), (members.val[idx.val.toNat]'hlt).sub = sub
       else
        ∀ m ∈ members.val, m.sub ≠ sub) := by
  unfold p4k_find_member_index
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq members hlen
  rw [hlen_eq, b_ok]
  have h0v : (0#i32 : I32).val = 0 := by simp
  obtain ⟨res, hres, hspec⟩ :=
    find_member_index_loop_spec n members sub hn hlen members.val.length 0#i32
      (by omega) (by omega) (by omega)
  dsimp only
  rw [hres, b_ok]
  cases res with
  | inl idx =>
    obtain ⟨h1, h2, _, h4⟩ := hspec
    refine ⟨idx, rfl, ?_⟩
    rw [ite_eq_left h1]
    exact ⟨h2, h4⟩
  | inr _ =>
    refine ⟨(-1)#i32, rfl, ?_⟩
    have hm1 : ¬ (0 ≤ ((-1)#i32 : I32).val) := by decide
    rw [ite_eq_right hm1]
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
    exact hspec j (by omega) hj

-- 3. `p4k_find_pin_index`
theorem find_pin_index_loop_spec (n : I32) (pins : Pion.Array PinnedMemberKey) (sub : Str)
    (hn : n.val = pins.val.length) (hlen : pins.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      ∃ res, p4k_find_pin_index_loop0 n pins sub i = ok res ∧
        (match res with
         | .inl idx => 0 ≤ idx.val ∧ idx.val < pins.val.length ∧
             i.val ≤ idx.val ∧ ∀ (hlt : idx.val.toNat < pins.val.length), (pins.val[idx.val.toNat]'hlt).sub = sub
         | .inr _ => ∀ j, i.val.toNat ≤ j → (hj : j < pins.val.length) →
             (pins.val[j]'hj).sub ≠ sub) := by
  intro k
  induction k with
  | zero =>
    intro i hi0 hle hk
    have hb : p4k_find_pin_index_loop0.body n pins sub i = ok (.done (.inr i)) := by
      unfold p4k_find_pin_index_loop0.body
      have hlt : ¬ (i < n) := by intro h; have : i.val < n.val := h; omega
      rw [ite_eq_right hlt]
    unfold p4k_find_pin_index_loop0
    rw [loop_step_done hb]
    exact ⟨.inr i, rfl, fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < pins.val.length := by omega
    cases hEq : Rt.eq pins.val[i.val.toNat].sub sub
    · have hb : p4k_find_pin_index_loop0.body n pins sub i = ok (.cont (Pion.I32.add i 1#i32)) := by
        unfold p4k_find_pin_index_loop0.body
        rw [ite_eq_left hlt, arr_get_eq pins i hi0 (by omega), b_ok, hEq]
        simp
      have h1v : (1#i32 : I32).val = 1 := by simp
      have ha : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
      obtain ⟨res, hres, hspec⟩ := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
      unfold p4k_find_pin_index_loop0 at hres ⊢
      rw [loop_step_cont hb, hres]
      refine ⟨res, rfl, ?_⟩
      cases res with
      | inl idx =>
        obtain ⟨h1, h2, h3, h4⟩ := hspec
        exact ⟨h1, h2, by omega, h4⟩
      | inr _ =>
        intro j hj1 hj2
        by_cases hjeq : j = i.val.toNat
        · subst hjeq; exact (rt_eq_false_iff _ _).1 hEq
        · exact hspec j (by omega) hj2
    · have hb : p4k_find_pin_index_loop0.body n pins sub i = ok (.done (.inl i)) := by
        unfold p4k_find_pin_index_loop0.body
        rw [ite_eq_left hlt, arr_get_eq pins i hi0 (by omega), b_ok, hEq]
        simp
      unfold p4k_find_pin_index_loop0
      rw [loop_step_done hb]
      exact ⟨.inl i, rfl, hi0, by omega, le_refl _, fun _ => (rt_eq_true_iff _ _).1 hEq⟩

theorem p4k_find_pin_index_spec (pins : Pion.Array PinnedMemberKey) (sub : Str)
    (hlen : pins.val.length ≤ 2147483647) :
    ∃ idx : I32, p4k_find_pin_index pins sub = ok idx ∧
      (if 0 ≤ idx.val then
        idx.val < pins.val.length ∧ ∀ (hlt : idx.val.toNat < pins.val.length), (pins.val[idx.val.toNat]'hlt).sub = sub
       else
        ∀ p ∈ pins.val, p.sub ≠ sub) := by
  unfold p4k_find_pin_index
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq pins hlen
  rw [hlen_eq, b_ok]
  have h0v : (0#i32 : I32).val = 0 := by simp
  obtain ⟨res, hres, hspec⟩ :=
    find_pin_index_loop_spec n pins sub hn hlen pins.val.length 0#i32
      (by omega) (by omega) (by omega)
  dsimp only
  rw [hres, b_ok]
  cases res with
  | inl idx =>
    obtain ⟨h1, h2, _, h4⟩ := hspec
    refine ⟨idx, rfl, ?_⟩
    rw [ite_eq_left h1]
    exact ⟨h2, h4⟩
  | inr _ =>
    refine ⟨(-1)#i32, rfl, ?_⟩
    have hm1 : ¬ (0 ≤ ((-1)#i32 : I32).val) := by decide
    rw [ite_eq_right hm1]
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    exact hspec j (by omega) hj

-- 4. `p4k_count_owners`
theorem count_owners_loop_spec (n : I32) (members : Pion.Array KernelMember)
    (hn : n.val = members.val.length) (hlen : members.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i count : I32),
      0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      0 ≤ count.val → count.val ≤ i.val →
      ∃ c_out : I32, p4k_count_owners_loop0 n members i count = ok (n, c_out) ∧
        c_out.val = count.val + (members.val.drop i.val.toNat).countP (fun m => Rt.eq m.role .Owner) := by
  intro k
  induction k with
  | zero =>
    intro i count hi0 hle hk hc0 hci
    have hieq : i = n := i32_ext (by omega)
    subst hieq
    have hb : p4k_count_owners_loop0.body i members i count = ok (.done (i, count)) := by
      unfold p4k_count_owners_loop0.body
      have hlt : ¬ (i < i) := by intro h; have : i.val < i.val := h; omega
      rw [ite_eq_right hlt]
    have hdrop : members.val.drop i.val.toNat = [] := List.drop_eq_nil_of_le (by omega)
    unfold p4k_count_owners_loop0
    rw [loop_step_done hb]
    exact ⟨count, rfl, by simp [hdrop]⟩
  | succ k ih =>
    intro i count hi0 hle hk hc0 hci
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < members.val.length := by omega
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
    have hdrop_cons : members.val.drop i.val.toNat =
        members.val[i.val.toNat] :: members.val.drop (i.val.toNat + 1) :=
      List.drop_eq_getElem_cons hi_lt
    cases hOw : Rt.eq members.val[i.val.toNat].role .Owner
    · have hb : p4k_count_owners_loop0.body n members i count = ok (.cont (Pion.I32.add i 1#i32, count)) := by
        unfold p4k_count_owners_loop0.body
        rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hOw]
        simp
      obtain ⟨c_out, hrec, hval⟩ := ih (Pion.I32.add i 1#i32) count (by omega) (by omega) (by omega) hc0 (by omega)
      have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
      rw [htoNat] at hval
      unfold p4k_count_owners_loop0 at hrec ⊢
      rw [loop_step_cont hb, hrec]
      refine ⟨c_out, rfl, ?_⟩
      rw [hdrop_cons, List.countP_cons, hOw]; simp; omega
    · have hc1 : (Pion.I32.add count 1#i32).val = count.val + 1 :=
        i32_add_val count 1#i32 (by omega) (by omega)
      have hb : p4k_count_owners_loop0.body n members i count =
          ok (.cont (Pion.I32.add i 1#i32, Pion.I32.add count 1#i32)) := by
        unfold p4k_count_owners_loop0.body
        rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hOw]
        simp
      obtain ⟨c_out, hrec, hval⟩ := ih (Pion.I32.add i 1#i32) (Pion.I32.add count 1#i32)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
      rw [htoNat] at hval
      unfold p4k_count_owners_loop0 at hrec ⊢
      rw [loop_step_cont hb, hrec]
      refine ⟨c_out, rfl, ?_⟩
      rw [hdrop_cons, List.countP_cons, hOw]; simp; omega

theorem p4k_count_owners_eq (members : Pion.Array KernelMember)
    (hlen : members.val.length ≤ 2147483647) :
    ∃ c : I32, p4k_count_owners members = ok c ∧
      c.val = (members.val.countP (fun m => Rt.eq m.role .Owner) : Int) := by
  unfold p4k_count_owners
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq members hlen
  rw [hlen_eq, b_ok]
  have h0v : (0#i32 : I32).val = 0 := by simp
  obtain ⟨c_out, hloop, hval⟩ := count_owners_loop_spec n members hn hlen members.val.length 0#i32 0#i32
    (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only
  rw [hloop, b_ok]
  have hdrop0 : members.val.drop (0#i32 : I32).val.toNat = members.val := by simp
  rw [hdrop0] at hval
  exact ⟨c_out, rfl, by omega⟩

-- 5. `p4k_migrated_member_exists`
theorem migrated_member_exists_loop_spec (n : I32) (members : Pion.Array MigratedMemberP4) (sub : Str)
    (hn : n.val = members.val.length) (hlen : members.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      p4k_migrated_member_exists_loop0 n members sub i =
        ok (if (members.val.drop i.val.toNat).any (fun m => Rt.eq m.sub sub) then .inl true else .inr n) := by
  intro k
  induction k with
  | zero =>
    intro i hi0 hle hk
    have hieq : i = n := i32_ext (by omega)
    subst hieq
    have hb : p4k_migrated_member_exists_loop0.body i members sub i = ok (.done (.inr i)) := by
      unfold p4k_migrated_member_exists_loop0.body
      have hlt : ¬ (i < i) := by intro h; have : i.val < i.val := h; omega
      rw [ite_eq_right hlt]
    have hdrop : members.val.drop i.val.toNat = [] := List.drop_eq_nil_of_le (by omega)
    unfold p4k_migrated_member_exists_loop0
    rw [loop_step_done hb]; simp [hdrop]
  | succ k ih =>
    intro i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < members.val.length := by omega
    have hdrop_cons : members.val.drop i.val.toNat =
        members.val[i.val.toNat] :: members.val.drop (i.val.toNat + 1) :=
      List.drop_eq_getElem_cons hi_lt
    cases hEq : Rt.eq members.val[i.val.toNat].sub sub
    · have hb : p4k_migrated_member_exists_loop0.body n members sub i = ok (.cont (Pion.I32.add i 1#i32)) := by
        unfold p4k_migrated_member_exists_loop0.body
        rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hEq]
        simp
      have h1v : (1#i32 : I32).val = 1 := by simp
      have ha : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
      have hrec := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
      have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
      rw [htoNat] at hrec
      unfold p4k_migrated_member_exists_loop0 at hrec ⊢
      rw [loop_step_cont hb, hrec, hdrop_cons, List.any_cons, hEq, Bool.false_or]
    · have hb : p4k_migrated_member_exists_loop0.body n members sub i = ok (.done (.inl true)) := by
        unfold p4k_migrated_member_exists_loop0.body
        rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hEq]
        simp
      unfold p4k_migrated_member_exists_loop0
      rw [loop_step_done hb, hdrop_cons, List.any_cons, hEq, Bool.true_or]; rfl

theorem p4k_migrated_member_exists_eq (members : Pion.Array MigratedMemberP4) (sub : Str)
    (hlen : members.val.length ≤ 2147483647) :
    p4k_migrated_member_exists members sub = ok (members.val.any (fun m => Rt.eq m.sub sub)) := by
  unfold p4k_migrated_member_exists
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq members hlen
  rw [hlen_eq, b_ok]
  have h0v : (0#i32 : I32).val = 0 := by simp
  have hloop := migrated_member_exists_loop_spec n members sub hn hlen members.val.length 0#i32
    (by omega) (by omega) (by omega)
  dsimp only
  rw [hloop, b_ok]
  have hdrop0 : members.val.drop (0#i32 : I32).val.toNat = members.val := by simp
  rw [hdrop0]
  cases members.val.any (fun m => Rt.eq m.sub sub) <;> rfl

-- 6. `p4k_find_epoch_key_exact`
theorem find_epoch_key_exact_loop_spec (n : I32) (keys : Pion.Array KernelEpochKeyRef)
    (sub : Str) (epoch : U64) (boxed_hash : Str)
    (hn : n.val = keys.val.length) (hlen : keys.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      ∃ res, p4k_find_epoch_key_exact_loop0 n keys sub epoch boxed_hash i = ok res ∧
        (match res with
         | .inl idx => 0 ≤ idx.val ∧ idx.val < keys.val.length ∧
             ∀ (hlt : idx.val.toNat < keys.val.length),
               let ek := keys.val[idx.val.toNat]'hlt
               ek.sub = sub ∧ ek.epoch = epoch ∧ ek.boxed_hash = boxed_hash
         | .inr _ => ∀ j, i.val.toNat ≤ j → (hj : j < keys.val.length) →
             let ek := keys.val[j]'hj
             ¬ (ek.sub = sub ∧ ek.epoch = epoch ∧ ek.boxed_hash = boxed_hash)) := by
  intro k
  induction k with
  | zero =>
    intro i hi0 hle hk
    have hb : p4k_find_epoch_key_exact_loop0.body n keys sub epoch boxed_hash i = ok (.done (.inr i)) := by
      unfold p4k_find_epoch_key_exact_loop0.body
      have hlt : ¬ (i < n) := by intro h; have : i.val < n.val := h; omega
      rw [ite_eq_right hlt]
    unfold p4k_find_epoch_key_exact_loop0
    rw [loop_step_done hb]
    exact ⟨.inr i, rfl, fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < keys.val.length := by omega
    set ek := keys.val[i.val.toNat]'hi_lt
    cases hEq : (((Rt.eq ek.sub sub) && (ek.epoch == epoch)) && (Rt.eq ek.boxed_hash boxed_hash))
    · have hb : p4k_find_epoch_key_exact_loop0.body n keys sub epoch boxed_hash i = ok (.cont (Pion.I32.add i 1#i32)) := by
        unfold p4k_find_epoch_key_exact_loop0.body
        rw [ite_eq_left hlt, arr_get_eq keys i hi0 (by omega), b_ok]
        change (if ((((Rt.eq ek.sub sub) && (ek.epoch == epoch)) && (Rt.eq ek.boxed_hash boxed_hash)) = true) then _ else _) = _
        rw [hEq, ite_eq_right Bool.false_ne_true]
      have h1v : (1#i32 : I32).val = 1 := by simp
      have ha : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
      obtain ⟨res, hres, hspec⟩ := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
      unfold p4k_find_epoch_key_exact_loop0 at hres ⊢
      rw [loop_step_cont hb, hres]
      refine ⟨res, rfl, ?_⟩
      cases res with
      | inl idx => exact hspec
      | inr _ =>
        intro j hj1 hj2
        by_cases hjeq : j = i.val.toNat
        · subst hjeq
          dsimp only
          rintro ⟨h1, h2, h3⟩
          have ht : (((Rt.eq ek.sub sub) && (ek.epoch == epoch)) && (Rt.eq ek.boxed_hash boxed_hash)) = true := by
            simp [ek, h1, h2, h3, rt_eq_self]
          rw [ht] at hEq; cases hEq
        · exact hspec j (by omega) hj2
    · have hb : p4k_find_epoch_key_exact_loop0.body n keys sub epoch boxed_hash i = ok (.done (.inl i)) := by
        unfold p4k_find_epoch_key_exact_loop0.body
        rw [ite_eq_left hlt, arr_get_eq keys i hi0 (by omega), b_ok]
        change (if ((((Rt.eq ek.sub sub) && (ek.epoch == epoch)) && (Rt.eq ek.boxed_hash boxed_hash)) = true) then _ else _) = _
        rw [hEq, ite_eq_left rfl]
      unfold p4k_find_epoch_key_exact_loop0
      rw [loop_step_done hb]
      simp only [Bool.and_eq_true, rt_eq_true_iff, beq_iff_eq] at hEq
      exact ⟨.inl i, rfl, hi0, by omega, fun _ => ⟨hEq.1.1, hEq.1.2, hEq.2⟩⟩

theorem p4k_find_epoch_key_exact_spec (keys : Pion.Array KernelEpochKeyRef)
    (sub : Str) (epoch : U64) (boxed_hash : Str)
    (hlen : keys.val.length ≤ 2147483647) :
    ∃ idx : I32, p4k_find_epoch_key_exact keys sub epoch boxed_hash = ok idx ∧
      (if 0 ≤ idx.val then
        idx.val < keys.val.length ∧
          ∀ (hlt : idx.val.toNat < keys.val.length),
            let ek := keys.val[idx.val.toNat]'hlt
            ek.sub = sub ∧ ek.epoch = epoch ∧ ek.boxed_hash = boxed_hash
       else
        Pt.droppass_profile4.KernelEpochKeyRef.mk sub epoch boxed_hash ∉ keys.val) := by
  unfold p4k_find_epoch_key_exact
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq keys hlen
  rw [hlen_eq, b_ok]
  have h0v : (0#i32 : I32).val = 0 := by simp
  obtain ⟨res, hres, hspec⟩ :=
    find_epoch_key_exact_loop_spec n keys sub epoch boxed_hash hn hlen keys.val.length 0#i32
      (by omega) (by omega) (by omega)
  dsimp only
  rw [hres, b_ok]
  cases res with
  | inl idx =>
    obtain ⟨h1, h2, h3⟩ := hspec
    refine ⟨idx, rfl, ?_⟩
    rw [ite_eq_left h1]
    exact ⟨h2, h3⟩
  | inr _ =>
    refine ⟨(-1)#i32, rfl, ?_⟩
    have hm1 : ¬ (0 ≤ ((-1)#i32 : I32).val) := by decide
    rw [ite_eq_right hm1]
    intro hmem
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.1 hmem
    exact hspec j (by omega) hj (by rw [heq]; exact ⟨rfl, rfl, rfl⟩)

-- 7. `p4k_has_epoch_key_for_sub_epoch`
theorem has_epoch_key_for_sub_epoch_loop_spec (n : I32) (keys : Pion.Array KernelEpochKeyRef)
    (sub : Str) (epoch : U64)
    (hn : n.val = keys.val.length) (hlen : keys.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      p4k_has_epoch_key_for_sub_epoch_loop0 n keys sub epoch i =
        ok (if (keys.val.drop i.val.toNat).any (fun ek => Rt.eq ek.sub sub && (ek.epoch == epoch)) then .inl true else .inr n) := by
  intro k
  induction k with
  | zero =>
    intro i hi0 hle hk
    have hieq : i = n := i32_ext (by omega)
    subst hieq
    have hb : p4k_has_epoch_key_for_sub_epoch_loop0.body i keys sub epoch i = ok (.done (.inr i)) := by
      unfold p4k_has_epoch_key_for_sub_epoch_loop0.body
      have hlt : ¬ (i < i) := by intro h; have : i.val < i.val := h; omega
      rw [ite_eq_right hlt]
    have hdrop : keys.val.drop i.val.toNat = [] := List.drop_eq_nil_of_le (by omega)
    unfold p4k_has_epoch_key_for_sub_epoch_loop0
    rw [loop_step_done hb]; simp [hdrop]
  | succ k ih =>
    intro i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < keys.val.length := by omega
    have hdrop_cons : keys.val.drop i.val.toNat = keys.val[i.val.toNat] :: keys.val.drop (i.val.toNat + 1) :=
      List.drop_eq_getElem_cons hi_lt
    set ek := keys.val[i.val.toNat]
    cases hsub : Rt.eq ek.sub sub
    · have hb : p4k_has_epoch_key_for_sub_epoch_loop0.body n keys sub epoch i = ok (.cont (Pion.I32.add i 1#i32)) := by
        unfold p4k_has_epoch_key_for_sub_epoch_loop0.body
        rw [ite_eq_left hlt, arr_get_eq keys i hi0 (by omega), b_ok]
        have hsub' : Rt.eq (keys.val[i.val.toNat]'hi_lt).sub sub = false := hsub
        simp [hsub']
      have h1v : (1#i32 : I32).val = 1 := by simp
      have ha : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
      have hrec := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
      have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
      rw [htoNat] at hrec
      unfold p4k_has_epoch_key_for_sub_epoch_loop0 at hrec ⊢
      rw [loop_step_cont hb, hrec, hdrop_cons, List.any_cons]
      have hsub' : Rt.eq (keys.val[i.val.toNat]'hi_lt).sub sub = false := hsub
      rw [show (Rt.eq ek.sub sub && (ek.epoch == epoch)) = false by rw [hsub, Bool.false_and], Bool.false_or]
    · cases hep : (ek.epoch == epoch)
      · have hb : p4k_has_epoch_key_for_sub_epoch_loop0.body n keys sub epoch i = ok (.cont (Pion.I32.add i 1#i32)) := by
          unfold p4k_has_epoch_key_for_sub_epoch_loop0.body
          rw [ite_eq_left hlt, arr_get_eq keys i hi0 (by omega), b_ok]
          have hsub' : Rt.eq (keys.val[i.val.toNat]'hi_lt).sub sub = true := hsub
          have hep' : ((keys.val[i.val.toNat]'hi_lt).epoch == epoch) = false := hep
          simp [hsub', hep']
        have h1v : (1#i32 : I32).val = 1 := by simp
        have ha : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
        have hrec := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
        have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
        rw [htoNat] at hrec
        unfold p4k_has_epoch_key_for_sub_epoch_loop0 at hrec ⊢
        rw [loop_step_cont hb, hrec, hdrop_cons, List.any_cons]
        rw [show (Rt.eq ek.sub sub && (ek.epoch == epoch)) = false by rw [hsub, hep, Bool.true_and], Bool.false_or]
      · have hb : p4k_has_epoch_key_for_sub_epoch_loop0.body n keys sub epoch i = ok (.done (.inl true)) := by
          unfold p4k_has_epoch_key_for_sub_epoch_loop0.body
          rw [ite_eq_left hlt, arr_get_eq keys i hi0 (by omega), b_ok]
          have hsub' : Rt.eq (keys.val[i.val.toNat]'hi_lt).sub sub = true := hsub
          have hep' : ((keys.val[i.val.toNat]'hi_lt).epoch == epoch) = true := hep
          simp [hsub', hep']
        unfold p4k_has_epoch_key_for_sub_epoch_loop0
        rw [loop_step_done hb, hdrop_cons, List.any_cons]
        rw [show (Rt.eq ek.sub sub && (ek.epoch == epoch)) = true by rw [hsub, hep, Bool.true_and], Bool.true_or]; rfl

theorem p4k_has_epoch_key_for_sub_epoch_eq (keys : Pion.Array KernelEpochKeyRef)
    (sub : Str) (epoch : U64) (hlen : keys.val.length ≤ 2147483647) :
    p4k_has_epoch_key_for_sub_epoch keys sub epoch =
      ok (keys.val.any (fun ek => Rt.eq ek.sub sub && (ek.epoch == epoch))) := by
  unfold p4k_has_epoch_key_for_sub_epoch
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq keys hlen
  rw [hlen_eq, b_ok]
  have h0v : (0#i32 : I32).val = 0 := by simp
  have hloop := has_epoch_key_for_sub_epoch_loop_spec n keys sub epoch hn hlen keys.val.length 0#i32
    (by omega) (by omega) (by omega)
  dsimp only
  rw [hloop, b_ok]
  have hdrop0 : keys.val.drop (0#i32 : I32).val.toNat = keys.val := by simp
  rw [hdrop0]
  cases keys.val.any (fun ek => Rt.eq ek.sub sub && (ek.epoch == epoch)) <;> rfl

end DropPassProofs
