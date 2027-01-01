import DropPassProofs.Common

/-!
Formal security & liveness proofs for DropPass Profile 4 Q1 (`members_p4_kernel.pion`):
1. Public-key pinning invariant (active `members` + historical removed `pins`):
   without 24-word recovery endorsement (`recovery_endorsed = false`), ANY key change
   for a member in `members` or `pins` ALWAYS returns `Err(.PinnedKeyMismatch sub)`.
2. Strict pin check (`p4k_all_members_strictly_pinned`): accepts iff EVERY member is
   in `pins` with exact matching key hashes (blocks unpinned unknown members AND key swaps).
3. Role permission guards (`p4k_change_member_role` & `p4k_batch_remove_and_rekey`):
   - Regular `.Member` cannot change roles or initiate `extra_removals`.
   - `.Admin` cannot demote/promote an `.Owner` or remove an active `.Owner` via `extra_removals`.
   - Normal state can NEVER have 0 Owners.
4. Atomic batch removal & zero leakage (`p4k_batch_remove_and_rekey`):
   - Strictly increments `key_epoch` (`next_epoch = key_epoch + 1`) and clears `rekey_pending = false`.
   - Zero leakage: `next_keys` NEVER contains any removed member NOR any unpinned unknown member.
   - Survivor historical readability: every historical key (`epoch ≤ key_epoch`) of a survivor is retained.
5. Liveness / No permanent freeze deadlock (`batch_rekey_liveness_no_permanent_freeze`):
   For ANY non-empty pinned member set experiencing 1..N departures (including sole Owner,
   all Owners, and all Admins) with ≥ 1 surviving member, there ALWAYS exists a valid batch
   rekey transition clearing `rekey_pending = false` and restoring ≥ 1 valid `.Owner`.
-/
open Aeneas
open Aeneas.Std hiding Str
open Result ControlFlow Pion
open PionLean.Sem
open droppass_profile4

noncomputable section

namespace DropPassProofs.Members

def PinMatches (pin : PinnedMemberKey) (enc sign rec : Str) : Prop :=
  pin.enc_pk_hash = enc ∧ pin.sign_pk_hash = sign ∧ pin.recovery_sign_pk_hash = rec

def MemberMatchesKeys (m : KernelMember) (enc sign rec : Str) : Prop :=
  m.enc_pk_hash = enc ∧ m.sign_pk_hash = sign ∧ m.recovery_sign_pk_hash = rec

def UniqueMemberSubs (members : List KernelMember) : Prop :=
  members.Pairwise (fun a b => a.sub ≠ b.sub)

def UniquePinSubs (pins : List PinnedMemberKey) : Prop :=
  pins.Pairwise (fun a b => a.sub ≠ b.sub)

theorem unique_member_eq {members : List KernelMember} (hu : UniqueMemberSubs members)
    {i j : Nat} (hi : i < members.length) (hj : j < members.length)
    (heq : members[i].sub = members[j].sub) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (List.pairwise_iff_getElem.1 hu) i j hi hj hlt heq
  · exact (List.pairwise_iff_getElem.1 hu) j i hj hi hgt heq.symm

theorem unique_pin_eq {pins : List PinnedMemberKey} (hu : UniquePinSubs pins)
    {i j : Nat} (hi : i < pins.length) (hj : j < pins.length)
    (heq : pins[i].sub = pins[j].sub) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (List.pairwise_iff_getElem.1 hu) i j hi hj hlt heq
  · exact (List.pairwise_iff_getElem.1 hu) j i hj hi hgt heq.symm

theorem pin_matches_iff (pin : PinnedMemberKey) (enc sign rec : Str) :
    p4k_pin_matches pin enc sign rec = ok true ↔ PinMatches pin enc sign rec := by
  unfold p4k_pin_matches PinMatches
  simp [rt_eq_true_iff, and_assoc]

theorem pin_matches_false_iff (pin : PinnedMemberKey) (enc sign rec : Str) :
    p4k_pin_matches pin enc sign rec = ok false ↔ ¬ PinMatches pin enc sign rec := by
  unfold p4k_pin_matches PinMatches
  simp only [Result.ok.injEq, Bool.and_eq_false_iff, rt_eq_false_iff, not_and]
  tauto

theorem countP_le_one_of_unique_sub {members : List KernelMember} (hu : UniqueMemberSubs members)
    (target_sub : Str) (honly : ∀ o ∈ members, o.role = .Owner → o.sub = target_sub) :
    members.countP (fun m => Rt.eq m.role .Owner) ≤ 1 := by
  induction members with
  | nil => simp
  | cons hd tl ih =>
    unfold UniqueMemberSubs at hu
    rw [List.pairwise_cons] at hu
    have htl_only : ∀ o ∈ tl, o.role = .Owner → o.sub = target_sub :=
      fun o ho hr => honly o (List.mem_cons_of_mem _ ho) hr
    rw [List.countP_cons]
    cases hhd : Rt.eq hd.role .Owner
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hu.2 htl_only
    · simp only [↓reduceIte]
      have hhd_sub : hd.sub = target_sub := honly hd List.mem_cons_self ((rt_eq_true_iff _ _).1 hhd)
      have htl_zero : tl.countP (fun m => Rt.eq m.role .Owner) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hxr
        have hx_sub : x.sub = target_sub := htl_only x hx ((rt_eq_true_iff _ _).1 hxr)
        exact hu.1 x hx (hhd_sub.trans hx_sub.symm)
      omega

-- ============================================================================
-- 1. PUBLIC-KEY PINNING INVARIANT (ACTIVE MEMBERS + HISTORICAL REMOVED PINS)
-- ============================================================================

theorem verify_key_active_member_mismatch
    (members : Pion.Array KernelMember) (pins : Pion.Array PinnedMemberKey)
    (sub enc sign rec : Str)
    (hm_len : members.val.length ≤ 2147483647)
    (hu : UniqueMemberSubs members.val)
    (m : KernelMember) (hm : m ∈ members.val) (hsub : m.sub = sub)
    (hdiff : ¬ MemberMatchesKeys m enc sign rec) :
    p4k_verify_key_against_pins_and_members members pins sub enc sign rec false =
      ok (.Err (.PinnedKeyMismatch sub)) := by
  unfold p4k_verify_key_against_pins_and_members
  obtain ⟨m_idx, hfind, hspec⟩ := p4k_find_member_index_spec members sub hm_len
  rw [hfind, b_ok]
  have hm_ge : 0 ≤ m_idx.val := by
    by_contra hlt
    rw [if_neg hlt] at hspec
    exact hspec m hm hsub
  rw [if_pos hm_ge] at hspec
  have hge_dec : decide (m_idx >= 0#i32) = true := by
    have : m_idx >= 0#i32 := by show (0#i32 : I32).val ≤ m_idx.val; simp; omega
    simp [this]
  rw [if_pos (by exact hge_dec)]
  rw [arr_get_eq members m_idx hm_ge hspec.1, b_ok]
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
  have hidx_eq : m_idx.val.toNat = j :=
    unique_member_eq hu (by omega) hj ((hspec.2 (by omega)).trans hsub.symm)
  have hsame_false : (((Rt.eq (members.val[m_idx.val.toNat]'(by omega)).enc_pk_hash enc) &&
      (Rt.eq (members.val[m_idx.val.toNat]'(by omega)).sign_pk_hash sign)) &&
      (Rt.eq (members.val[m_idx.val.toNat]'(by omega)).recovery_sign_pk_hash rec)) = false := by
    simp only [hidx_eq]
    cases h1 : Rt.eq members.val[j].enc_pk_hash enc <;>
    cases h2 : Rt.eq members.val[j].sign_pk_hash sign <;>
    cases h3 : Rt.eq members.val[j].recovery_sign_pk_hash rec <;> simp
    exfalso; apply hdiff
    exact ⟨(rt_eq_true_iff _ _).1 h1, (rt_eq_true_iff _ _).1 h2, (rt_eq_true_iff _ _).1 h3⟩
  simp [hsame_false]

theorem verify_key_pin_tail_mismatch
    (pins : Pion.Array PinnedMemberKey) (m_idx : I32) (sub enc sign rec : Str)
    (hp_len : pins.val.length ≤ 2147483647)
    (hup : UniquePinSubs pins.val)
    (pin : PinnedMemberKey) (hp : pin ∈ pins.val) (hsub : pin.sub = sub)
    (hdiff : ¬ PinMatches pin enc sign rec) :
    p4k_verify_key_pin_tail pins m_idx sub enc sign rec false =
      ok (.Err (.PinnedKeyMismatch sub)) := by
  unfold p4k_verify_key_pin_tail
  obtain ⟨p_idx, hfind_p, hspec_p⟩ := p4k_find_pin_index_spec pins sub hp_len
  rw [hfind_p, b_ok]
  have hp_ge : 0 ≤ p_idx.val := by
    by_contra hlt
    rw [if_neg hlt] at hspec_p
    exact hspec_p pin hp hsub
  rw [if_pos hp_ge] at hspec_p
  have hp_ge_dec : decide (p_idx >= 0#i32) = true := by
    have : p_idx >= 0#i32 := by show (0#i32 : I32).val ≤ p_idx.val; simp; omega
    simp [this]
  rw [if_pos (by exact hp_ge_dec)]
  rw [arr_get_eq pins p_idx hp_ge hspec_p.1, b_ok]
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
  have hidx_eq : p_idx.val.toNat = j :=
    unique_pin_eq hup (by omega) hj ((hspec_p.2 (by omega)).trans hsub.symm)
  have hpm_false : p4k_pin_matches (pins.val[p_idx.val.toNat]'(by omega)) enc sign rec = ok false := by
    simp only [hidx_eq]
    exact (pin_matches_false_iff _ _ _ _).2 hdiff
  rw [hpm_false, b_ok]
  simp

theorem verify_key_historical_pin_mismatch
    (members : Pion.Array KernelMember) (pins : Pion.Array PinnedMemberKey)
    (sub enc sign rec : Str)
    (hm_len : members.val.length ≤ 2147483647)
    (hp_len : pins.val.length ≤ 2147483647)
    (hup : UniquePinSubs pins.val)
    (pin : PinnedMemberKey) (hp : pin ∈ pins.val) (hsub : pin.sub = sub)
    (hdiff : ¬ PinMatches pin enc sign rec) :
    p4k_verify_key_against_pins_and_members members pins sub enc sign rec false =
      ok (.Err (.PinnedKeyMismatch sub)) := by
  unfold p4k_verify_key_against_pins_and_members
  obtain ⟨m_idx, hfind_m, hspec_m⟩ := p4k_find_member_index_spec members sub hm_len
  rw [hfind_m, b_ok]
  by_cases hm_ge : 0 ≤ m_idx.val
  · rw [if_pos hm_ge] at hspec_m
    have hge_dec : decide (m_idx >= 0#i32) = true := by
      have : m_idx >= 0#i32 := by show (0#i32 : I32).val ≤ m_idx.val; simp; omega
      simp [this]
    rw [ite_eq_left hge_dec, arr_get_eq members m_idx hm_ge hspec_m.1, b_ok]
    dsimp only
    split
    · rfl
    · exact verify_key_pin_tail_mismatch pins m_idx sub enc sign rec hp_len hup pin hp hsub hdiff
  · have hge_dec : decide (m_idx >= 0#i32) = false := by
      have : ¬ (m_idx >= 0#i32) := by intro h; have : (0#i32 : I32).val ≤ m_idx.val := h; simp at this; omega
      simp [this]
    rw [hge_dec, ite_eq_right Bool.false_ne_true]
    exact verify_key_pin_tail_mismatch pins m_idx sub enc sign rec hp_len hup pin hp hsub hdiff

-- ============================================================================
-- 2. STRICT PIN CHECK FOR REKEY (BLOCKS UNPINNED UNKNOWN MEMBERS & KEY SWAPS)
-- ============================================================================

def AllStrictlyPinned (pins : List PinnedMemberKey) (members : List KernelMember) : Prop :=
  ∀ m ∈ members, ∃ pin ∈ pins, pin.sub = m.sub ∧ PinMatches pin m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash

theorem all_members_strictly_pinned_loop_sound
    (n : I32) (pins : Pion.Array PinnedMemberKey) (members : Pion.Array KernelMember)
    (hn : n.val = members.val.length)
    (hp_len : pins.val.length ≤ 2147483647) (hm_len : members.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      (∀ res, p4k_all_members_strictly_pinned_loop0 n pins members i = ok (.inr res) →
        ∀ j, i.val.toNat ≤ j → (hj : j < members.val.length) →
          ∃ pin ∈ pins.val, pin.sub = (members.val[j]'hj).sub ∧
            PinMatches pin (members.val[j]'hj).enc_pk_hash (members.val[j]'hj).sign_pk_hash (members.val[j]'hj).recovery_sign_pk_hash) ∧
      ((∀ j, i.val.toNat ≤ j → (hj : j < members.val.length) →
          ∃ pin ∈ pins.val, pin.sub = (members.val[j]'hj).sub ∧
            PinMatches pin (members.val[j]'hj).enc_pk_hash (members.val[j]'hj).sign_pk_hash (members.val[j]'hj).recovery_sign_pk_hash) →
        UniquePinSubs pins.val →
        p4k_all_members_strictly_pinned_loop0 n pins members i = ok (.inr n)) := by
  intro k
  induction k with
  | zero =>
    intro i hi0 hle hk
    have hieq : i = n := i32_ext (by omega)
    subst hieq
    have hb : p4k_all_members_strictly_pinned_loop0.body i pins members i = ok (.done (.inr i)) := by
      unfold p4k_all_members_strictly_pinned_loop0.body
      have hlt : ¬ (i < i) := by intro h; have : i.val < i.val := h; omega
      rw [if_neg hlt]
    unfold p4k_all_members_strictly_pinned_loop0
    rw [loop_step_done hb]
    exact ⟨fun _ _ j hj1 hj2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < members.val.length := by omega
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
    have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
    have hih := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
    set m := members.val[i.val.toNat]'hi_lt
    obtain ⟨p_idx, hfind, hspec⟩ := p4k_find_pin_index_spec pins m.sub hp_len
    constructor
    · intro res hloop j hj1 hj2
      by_cases hp_lt : p_idx.val < 0
      · have hlt_dec : decide (p_idx < 0#i32) = true := by
          have : p_idx < 0#i32 := by show p_idx.val < (0#i32 : I32).val; simp; omega
          simp [this]
        have hb : p4k_all_members_strictly_pinned_loop0.body n pins members i =
            ok (.done (.inl (.Err (.PinnedKeyMismatch m.sub)))) := by
          unfold p4k_all_members_strictly_pinned_loop0.body
          rw [if_pos hlt, arr_get_eq members i hi0 (by omega), b_ok, hfind, b_ok, if_pos hlt_dec]
        unfold p4k_all_members_strictly_pinned_loop0 at hloop
        rw [loop_step_done hb] at hloop
        have := ok_inj hloop; cases this
      · have hp_ge : 0 ≤ p_idx.val := by omega
        rw [if_pos hp_ge] at hspec
        have hlt_dec : decide (p_idx < 0#i32) = false := by
          have : ¬ (p_idx < 0#i32) := by intro hc; have : p_idx.val < (0#i32 : I32).val := hc; simp at this; omega
          simp [this]
        set bpm := (((Rt.eq (pins.val[p_idx.val.toNat]'(by omega)).enc_pk_hash m.enc_pk_hash) &&
            (Rt.eq (pins.val[p_idx.val.toNat]'(by omega)).sign_pk_hash m.sign_pk_hash)) &&
            (Rt.eq (pins.val[p_idx.val.toNat]'(by omega)).recovery_sign_pk_hash m.recovery_sign_pk_hash))
        have hpm : p4k_pin_matches (pins.val[p_idx.val.toNat]'(by omega)) m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash = ok bpm := rfl
        cases hbpm : bpm
        · rw [hbpm] at hpm
          have hb : p4k_all_members_strictly_pinned_loop0.body n pins members i =
              ok (.done (.inl (.Err (.PinnedKeyMismatch m.sub)))) := by
            unfold p4k_all_members_strictly_pinned_loop0.body
            rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hfind, b_ok,
              hlt_dec, ite_eq_right Bool.false_ne_true, arr_get_eq pins p_idx hp_ge hspec.1, b_ok, hpm, b_ok,
              Bool.not_false, ite_eq_left rfl]
          unfold p4k_all_members_strictly_pinned_loop0 at hloop
          rw [loop_step_done hb] at hloop
          have := ok_inj hloop; cases this
        · rw [hbpm] at hpm
          have hb : p4k_all_members_strictly_pinned_loop0.body n pins members i =
              ok (.cont (Pion.I32.add i 1#i32)) := by
            unfold p4k_all_members_strictly_pinned_loop0.body
            rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hfind, b_ok,
              hlt_dec, ite_eq_right Bool.false_ne_true, arr_get_eq pins p_idx hp_ge hspec.1, b_ok, hpm, b_ok,
              Bool.not_true, ite_eq_right Bool.false_ne_true]
          unfold p4k_all_members_strictly_pinned_loop0 at hloop
          rw [loop_step_cont hb] at hloop
          by_cases hjeq : j = i.val.toNat
          · subst hjeq
            exact ⟨pins.val[p_idx.val.toNat]'(by omega), List.getElem_mem (by omega),
              hspec.2 (by omega), (pin_matches_iff _ _ _ _).1 hpm⟩
          · exact hih.1 res hloop j (by omega) hj2
    · intro hall hup
      obtain ⟨pin, hp_mem, hp_sub, hp_match⟩ := hall i.val.toNat (le_refl _) hi_lt
      have hp_ge : 0 ≤ p_idx.val := by
        by_contra hlt_p
        rw [if_neg hlt_p] at hspec
        exact hspec pin hp_mem hp_sub
      rw [if_pos hp_ge] at hspec
      have hnot_lt : ¬ (decide (p_idx < 0#i32) = true) := by
        simp only [decide_eq_true_eq]
        intro hc; have : p_idx.val < (0#i32 : I32).val := hc; simp at this; omega
      obtain ⟨pj, hpj, rfl⟩ := List.mem_iff_getElem.1 hp_mem
      have hidx_eq : p_idx.val.toNat = pj :=
        unique_pin_eq hup (by omega) hpj ((hspec.2 (by omega)).trans hp_sub.symm)
      have hpm : p4k_pin_matches (pins.val[p_idx.val.toNat]'(by omega)) m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash = ok true := by
        simp only [hidx_eq]
        exact (pin_matches_iff _ _ _ _).2 hp_match
      have hb : p4k_all_members_strictly_pinned_loop0.body n pins members i =
          ok (.cont (Pion.I32.add i 1#i32)) := by
        unfold p4k_all_members_strictly_pinned_loop0.body
        rw [if_pos hlt, arr_get_eq members i hi0 (by omega), b_ok, hfind, b_ok,
          if_neg hnot_lt, arr_get_eq pins p_idx hp_ge hspec.1, b_ok, hpm, b_ok]
        simp
      have hnext := hih.2 (fun j hj1 hj2 => hall j (by omega) hj2) hup
      unfold p4k_all_members_strictly_pinned_loop0 at hnext ⊢
      rw [loop_step_cont hb, hnext]

theorem all_members_strictly_pinned_sound
    (pins : Pion.Array PinnedMemberKey) (members : Pion.Array KernelMember)
    (hp_len : pins.val.length ≤ 2147483647) (hm_len : members.val.length ≤ 2147483647)
    (hok : p4k_all_members_strictly_pinned pins members = ok (.Ok ())) :
    AllStrictlyPinned pins.val members.val := by
  unfold p4k_all_members_strictly_pinned at hok
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq members hm_len
  rw [hlen_eq, b_ok] at hok
  dsimp only at hok
  have h0v : (0#i32 : I32).val = 0 := by simp
  obtain ⟨s, hl, hok⟩ := bind_eq_ok hok
  cases s with
  | inl r =>
    cases r with
    | Err _ => exact (ok_err_ne_ok hok).elim
    | Ok _ =>
      exfalso
      have : ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
          p4k_all_members_strictly_pinned_loop0 n pins members i ≠ ok (.inl (.Ok ())) := by
        intro k; induction k with
        | zero =>
          intro i hi0 hle hk
          have hb : p4k_all_members_strictly_pinned_loop0.body n pins members i = ok (.done (.inr i)) := by
            unfold p4k_all_members_strictly_pinned_loop0.body
            have hlt : ¬ (i < n) := by intro h; have : i.val < n.val := h; omega
            rw [ite_eq_right hlt]
          unfold p4k_all_members_strictly_pinned_loop0
          rw [loop_step_done hb]; intro hc; have := ok_inj hc; cases this
        | succ k ih =>
          intro i hi0 hle hk
          have hlt : i < n := by show i.val < n.val; omega
          obtain ⟨pi, hfi, hsi⟩ := p4k_find_pin_index_spec pins (members.val[i.val.toNat]'(by omega)).sub hp_len
          by_cases hp_lt : pi.val < 0
          · have hlt_dec : decide (pi < 0#i32) = true := by
              have : pi < 0#i32 := by show pi.val < (0#i32 : I32).val; simp; omega
              simp [this]
            have hb : p4k_all_members_strictly_pinned_loop0.body n pins members i =
                ok (.done (.inl (.Err (.PinnedKeyMismatch (members.val[i.val.toNat]'(by omega)).sub)))) := by
              unfold p4k_all_members_strictly_pinned_loop0.body
              rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hfi, b_ok, ite_eq_left hlt_dec]
            unfold p4k_all_members_strictly_pinned_loop0
            rw [loop_step_done hb]; intro hc; have := ok_inj hc; cases this
          · have hp_ge : 0 ≤ pi.val := by omega
            rw [if_pos hp_ge] at hsi
            have hlt_dec : decide (pi < 0#i32) = false := by
              have : ¬ (pi < 0#i32) := by intro hc; have : pi.val < (0#i32 : I32).val := hc; simp at this; omega
              simp [this]
            set bpm := (((Rt.eq (pins.val[pi.val.toNat]'(by omega)).enc_pk_hash (members.val[i.val.toNat]'(by omega)).enc_pk_hash) &&
                (Rt.eq (pins.val[pi.val.toNat]'(by omega)).sign_pk_hash (members.val[i.val.toNat]'(by omega)).sign_pk_hash)) &&
                (Rt.eq (pins.val[pi.val.toNat]'(by omega)).recovery_sign_pk_hash (members.val[i.val.toNat]'(by omega)).recovery_sign_pk_hash))
            have hpm : p4k_pin_matches (pins.val[pi.val.toNat]'(by omega))
                (members.val[i.val.toNat]'(by omega)).enc_pk_hash
                (members.val[i.val.toNat]'(by omega)).sign_pk_hash
                (members.val[i.val.toNat]'(by omega)).recovery_sign_pk_hash = ok bpm := rfl
            cases hbpm : bpm
            · rw [hbpm] at hpm
              have hb : p4k_all_members_strictly_pinned_loop0.body n pins members i =
                  ok (.done (.inl (.Err (.PinnedKeyMismatch (members.val[i.val.toNat]'(by omega)).sub)))) := by
                unfold p4k_all_members_strictly_pinned_loop0.body
                rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hfi, b_ok,
                  hlt_dec, ite_eq_right Bool.false_ne_true, arr_get_eq pins pi hp_ge hsi.1, b_ok, hpm, b_ok,
                  Bool.not_false, ite_eq_left rfl]
              unfold p4k_all_members_strictly_pinned_loop0
              rw [loop_step_done hb]; intro hc; have := ok_inj hc; cases this
            · rw [hbpm] at hpm
              have hb : p4k_all_members_strictly_pinned_loop0.body n pins members i =
                  ok (.cont (Pion.I32.add i 1#i32)) := by
                unfold p4k_all_members_strictly_pinned_loop0.body
                rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hfi, b_ok,
                  hlt_dec, ite_eq_right Bool.false_ne_true, arr_get_eq pins pi hp_ge hsi.1, b_ok, hpm, b_ok,
                  Bool.not_true, ite_eq_right Bool.false_ne_true]
              have h1v : (1#i32 : I32).val = 1 := by simp
              have hi1 : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
              unfold p4k_all_members_strictly_pinned_loop0
              rw [loop_step_cont hb]
              exact ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
      exact this members.val.length 0#i32 (by omega) (by omega) (by omega) hl
  | inr r =>
    have hspec := (all_members_strictly_pinned_loop_sound n pins members hn hp_len hm_len members.val.length 0#i32
      (by omega) (by omega) (by omega)).1 r hl
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
    exact hspec j (by omega) hj

theorem all_members_strictly_pinned_complete
    (pins : Pion.Array PinnedMemberKey) (members : Pion.Array KernelMember)
    (hp_len : pins.val.length ≤ 2147483647) (hm_len : members.val.length ≤ 2147483647)
    (hup : UniquePinSubs pins.val)
    (hall : AllStrictlyPinned pins.val members.val) :
    p4k_all_members_strictly_pinned pins members = ok (.Ok ()) := by
  unfold p4k_all_members_strictly_pinned
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq members hm_len
  rw [hlen_eq, b_ok]
  dsimp only
  have h0v : (0#i32 : I32).val = 0 := by simp
  have hl := (all_members_strictly_pinned_loop_sound n pins members hn hp_len hm_len members.val.length 0#i32
    (by omega) (by omega) (by omega)).2 (fun j _ hj => hall _ (List.getElem_mem hj)) hup
  rw [hl, b_ok]

-- ============================================================================
-- 3. ROLE PERMISSION GUARDS (`p4k_change_member_role`)
-- ============================================================================

theorem change_role_member_always_unauthorized
    (members : Pion.Array KernelMember) (actor_sub target_sub : Str) (new_role : MemberRole)
    (hm_len : members.val.length ≤ 2147483647) (hu : UniqueMemberSubs members.val)
    (a : KernelMember) (ha : a ∈ members.val) (hsub : a.sub = actor_sub) (hrole : a.role = .Member) :
    p4k_change_member_role members actor_sub target_sub new_role = ok (.Err .Unauthorized) := by
  unfold p4k_change_member_role
  obtain ⟨a_idx, hfind, hspec⟩ := p4k_find_member_index_spec members actor_sub hm_len
  rw [hfind, b_ok]
  have ha_ge : 0 ≤ a_idx.val := by
    by_contra hlt; rw [if_neg hlt] at hspec; exact hspec a ha hsub
  rw [if_pos ha_ge] at hspec
  have hnot_lt : ¬ (decide (a_idx < 0#i32) = true) := by
    simp only [decide_eq_true_eq]
    intro hc; have : a_idx.val < (0#i32 : I32).val := hc; simp at this; omega
  rw [if_neg hnot_lt, arr_get_eq members a_idx ha_ge hspec.1, b_ok]
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
  have hidx_eq : a_idx.val.toNat = j := unique_member_eq hu (by omega) hj ((hspec.2 (by omega)).trans hsub.symm)
  simp [hidx_eq, hrole, rt_eq_self]

theorem change_role_admin_cannot_touch_owner
    (members : Pion.Array KernelMember) (actor_sub target_sub : Str) (new_role : MemberRole)
    (hm_len : members.val.length ≤ 2147483647) (hu : UniqueMemberSubs members.val)
    (a t : KernelMember) (ha : a ∈ members.val) (hasub : a.sub = actor_sub) (harole : a.role = .Admin)
    (ht : t ∈ members.val) (htsub : t.sub = target_sub)
    (htouch : t.role = .Owner ∨ new_role = .Owner) :
    p4k_change_member_role members actor_sub target_sub new_role = ok (.Err .Unauthorized) := by
  unfold p4k_change_member_role
  obtain ⟨a_idx, hfind_a, hspec_a⟩ := p4k_find_member_index_spec members actor_sub hm_len
  rw [hfind_a, b_ok]
  have ha_ge : 0 ≤ a_idx.val := by
    by_contra hlt; rw [if_neg hlt] at hspec_a; exact hspec_a a ha hasub
  rw [if_pos ha_ge] at hspec_a
  have hnot_lt_a : ¬ (decide (a_idx < 0#i32) = true) := by
    simp only [decide_eq_true_eq]
    intro hc; have : a_idx.val < (0#i32 : I32).val := hc; simp at this; omega
  rw [if_neg hnot_lt_a, arr_get_eq members a_idx ha_ge hspec_a.1, b_ok]
  obtain ⟨ja, hja, rfl⟩ := List.mem_iff_getElem.1 ha
  have ha_eq : a_idx.val.toNat = ja := unique_member_eq hu (by omega) hja ((hspec_a.2 (by omega)).trans hasub.symm)
  have hne_mem : Rt.eq (members.val[a_idx.val.toNat]'(by omega)).role .Member = false := by
    simp only [ha_eq, harole]; exact (rt_eq_false_iff _ _).2 (by intro h; cases h)
  dsimp only
  rw [ite_eq_right (by simp [hne_mem])]
  obtain ⟨t_idx, hfind_t, hspec_t⟩ := p4k_find_member_index_spec members target_sub hm_len
  rw [hfind_t, b_ok]
  have ht_ge : 0 ≤ t_idx.val := by
    by_contra hlt; rw [if_neg hlt] at hspec_t; exact hspec_t t ht htsub
  rw [if_pos ht_ge] at hspec_t
  have hnot_lt_t : ¬ (decide (t_idx < 0#i32) = true) := by
    simp only [decide_eq_true_eq]
    intro hc; have : t_idx.val < (0#i32 : I32).val := hc; simp at this; omega
  rw [ite_eq_right hnot_lt_t, arr_get_eq members t_idx ht_ge hspec_t.1, b_ok]
  obtain ⟨jt, hjt, rfl⟩ := List.mem_iff_getElem.1 ht
  have ht_eq : t_idx.val.toNat = jt := unique_member_eq hu (by omega) hjt ((hspec_t.2 (by omega)).trans htsub.symm)
  have hne_ow : Rt.eq (members.val[a_idx.val.toNat]'(by omega)).role .Owner = false := by
    simp only [ha_eq, harole]; exact (rt_eq_false_iff _ _).2 (by intro h; cases h)
  have hcond : ((Rt.eq (members.val[t_idx.val.toNat]'(by omega)).role .Owner || Rt.eq new_role .Owner) &&
      !Rt.eq (members.val[a_idx.val.toNat]'(by omega)).role .Owner) = true := by
    rw [hne_ow]; simp only [Bool.not_false, Bool.and_true, Bool.or_eq_true]
    rcases htouch with hto | hno
    · left; simp only [ht_eq, hto]; exact rt_eq_self _
    · right; rw [hno]; exact rt_eq_self _
  rw [ite_eq_left hcond]

theorem change_role_loop_eq (n : I32) (members : Pion.Array KernelMember) (target_sub : Str) (new_role : MemberRole)
    (hn : n.val = members.val.length) (hm_len : members.val.length ≤ 2147483647) :
    ∀ (k : Nat) (out : Pion.Array KernelMember) (i : I32),
      0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      p4k_change_member_role_loop0 n members target_sub new_role out i =
        ok (⟨out.val ++ (members.val.drop i.val.toNat).map (fun m =>
          if Rt.eq m.sub target_sub then
            Pt.droppass_profile4.KernelMember.mk m.sub new_role m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash
          else m)⟩, n) := by
  intro k
  induction k with
  | zero =>
    intro out i hi0 hle hk
    have hieq : i = n := i32_ext (by omega)
    subst hieq
    have hb : p4k_change_member_role_loop0.body i members target_sub new_role out i = ok (.done (out, i)) := by
      unfold p4k_change_member_role_loop0.body
      have hlt : ¬ (i < i) := by intro h; have : i.val < i.val := h; omega
      rw [if_neg hlt]
    have hdrop : members.val.drop i.val.toNat = [] := List.drop_eq_nil_of_le (by omega)
    unfold p4k_change_member_role_loop0
    rw [loop_step_done hb]; simp [hdrop]
  | succ k ih =>
    intro out i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < members.val.length := by omega
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
    have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
    have hdrop_cons : members.val.drop i.val.toNat =
        members.val[i.val.toNat] :: members.val.drop (i.val.toNat + 1) :=
      List.drop_eq_getElem_cons hi_lt
    set m := members.val[i.val.toNat]
    let m' := if Rt.eq m.sub target_sub then
      Pt.droppass_profile4.KernelMember.mk m.sub new_role m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash
      else m
    have hpush_if : (if Rt.eq m.sub target_sub then
        Pion.Array.push out (Pt.droppass_profile4.KernelMember.mk m.sub new_role m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash)
      else Pion.Array.push out m) = Pion.Array.push out m' := by
      cases h : Rt.eq m.sub target_sub <;> simp [m', h]
    have hb : p4k_change_member_role_loop0.body n members target_sub new_role out i =
        ok (.cont (Pion.Array.push out m', Pion.I32.add i 1#i32)) := by
      unfold p4k_change_member_role_loop0.body
      rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok, hpush_if]
    have hrec := ih (Pion.Array.push out m') (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
    rw [htoNat] at hrec
    unfold p4k_change_member_role_loop0 at hrec ⊢
    rw [loop_step_cont hb, hrec]
    congr 1
    simp [Pion.Array.push, hdrop_cons, List.append_assoc, m']

theorem change_role_never_zero_owners
    (members out : Pion.Array KernelMember) (actor_sub target_sub : Str) (new_role : MemberRole)
    (hm_len : members.val.length ≤ 2147483647)
    (hu : UniqueMemberSubs members.val)
    (hhas_owner : ∃ o ∈ members.val, o.role = .Owner)
    (hok : p4k_change_member_role members actor_sub target_sub new_role = ok (.Ok out)) :
    ∃ o ∈ out.val, o.role = .Owner := by
  unfold p4k_change_member_role at hok
  obtain ⟨a_idx, hfa, hspa⟩ := p4k_find_member_index_spec members actor_sub hm_len
  rw [hfa, b_ok] at hok
  split at hok; · exact (ok_err_ne_ok hok).elim
  next ha_ge =>
    have ha_ge' : 0 ≤ a_idx.val := by
      simp only [decide_eq_true_eq] at ha_ge
      have : ¬ (a_idx.val < (0#i32 : I32).val) := ha_ge; simp at this; omega
    rw [if_pos ha_ge'] at hspa
    rw [arr_get_eq members a_idx ha_ge' hspa.1, b_ok] at hok
    dsimp only at hok
    split at hok; · exact (ok_err_ne_ok hok).elim
    obtain ⟨t_idx, hft, hst⟩ := p4k_find_member_index_spec members target_sub hm_len
    rw [hft, b_ok] at hok
    split at hok; · exact (ok_err_ne_ok hok).elim
    next ht_ge =>
      have ht_ge' : 0 ≤ t_idx.val := by
        simp only [decide_eq_true_eq] at ht_ge
        have : ¬ (t_idx.val < (0#i32 : I32).val) := ht_ge; simp at this; omega
      rw [if_pos ht_ge'] at hst
      rw [arr_get_eq members t_idx ht_ge' hst.1, b_ok] at hok
      split at hok; · exact (ok_err_ne_ok hok).elim
      obtain ⟨oc, hoc_eq, hoc_val⟩ := p4k_count_owners_eq members hm_len
      rw [hoc_eq, b_ok] at hok
      split at hok; · exact (ok_err_ne_ok hok).elim
      next hnot_sole =>
        obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq members hm_len
        rw [hlen_eq, b_ok] at hok
        have h0v : (0#i32 : I32).val = 0 := by simp
        have hloop := change_role_loop_eq n members target_sub new_role hn hm_len members.val.length (Pion.Array.ofList []) 0#i32
          (by omega) (by omega) (by omega)
        rw [hloop, b_ok2] at hok
        have hEq := ok_ok_inj hok; subst hEq
        simp only [Pion.Array.ofList, List.nil_append]
        have hdrop0 : members.val.drop (0#i32 : I32).val.toNat = members.val := by simp
        rw [hdrop0]
        by_cases hnr : new_role = .Owner
        · set t := members.val[t_idx.val.toNat]'(by omega)
          refine ⟨Pt.droppass_profile4.KernelMember.mk t.sub new_role t.enc_pk_hash t.sign_pk_hash t.recovery_sign_pk_hash, ?_, hnr⟩
          refine List.mem_map.2 ⟨t, List.getElem_mem (by omega), ?_⟩
          rw [ite_eq_left ((rt_eq_true_iff _ _).2 (hst.2 (by omega)))]
        · by_cases hother : ∃ o ∈ members.val, o.role = .Owner ∧ o.sub ≠ target_sub
          · obtain ⟨o, ho_mem, ho_role, ho_ne⟩ := hother
            refine ⟨o, List.mem_map.2 ⟨o, ho_mem, ?_⟩, ho_role⟩
            simp [(rt_eq_false_iff _ _).2 ho_ne]
          · exfalso
            have honly : ∀ o ∈ members.val, o.role = .Owner → o.sub = target_sub := by
              intro o ho hr; by_contra hne; exact hother ⟨o, ho, hr, hne⟩
            have hcnt_le : members.val.countP (fun m => Rt.eq m.role .Owner) ≤ 1 :=
              countP_le_one_of_unique_sub hu target_sub honly
            obtain ⟨o, ho_mem, ho_role⟩ := hhas_owner
            have ho_sub : o.sub = target_sub := honly o ho_mem ho_role
            obtain ⟨jo, hjo, rfl⟩ := List.mem_iff_getElem.1 ho_mem
            have hidx_eq : t_idx.val.toNat = jo := unique_member_eq hu (by omega) hjo ((hst.2 (by omega)).trans ho_sub.symm)
            have ht_owner : (members.val[t_idx.val.toNat]'(by omega)).role = .Owner := by
              simp [hidx_eq, ho_role]
            apply hnot_sole
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨(rt_eq_true_iff _ _).2 ht_owner, by simp [(rt_eq_false_iff _ _).2 hnr]⟩, ?_⟩
            show oc.val ≤ (1#i32 : I32).val
            have h1v : (1#i32 : I32).val = 1 := by simp
            omega

-- ============================================================================
-- 4. ATOMIC BATCH REMOVAL, ZERO LEAKAGE, HISTORY READABILITY & LIVENESS
-- ============================================================================

def BatchLoop0Inv (members : List KernelMember) (pending extra : List Str) (actor_sub : Str)
    (pref : List KernelMember)
    (survivors : List KernelMember) (removed_any extra_removed_owner : Bool)
    (so sa : I32) (actor_found : Bool) (actor_role : MemberRole) : Prop :=
  survivors = pref.filter (fun m => !(pending.any (fun s => Rt.eq s m.sub) || extra.any (fun s => Rt.eq s m.sub))) ∧
  (removed_any = true ↔ ∃ m ∈ pref, m.sub ∈ pending ∨ m.sub ∈ extra) ∧
  (extra_removed_owner = true ↔ ∃ m ∈ pref, m.sub ∈ extra ∧ m.role = .Owner) ∧
  so.val = (survivors.countP (fun m => Rt.eq m.role .Owner) : Int) ∧
  sa.val = (survivors.countP (fun m => Rt.eq m.role .Admin) : Int) ∧
  (actor_found = true ↔ ∃ m ∈ survivors, m.sub = actor_sub) ∧
  (actor_found = true → ∃ m ∈ survivors, m.sub = actor_sub ∧ m.role = actor_role)

theorem batch_rekey_loop0_spec
    (n : I32) (members : Pion.Array KernelMember) (pending extra : Pion.Array Str) (actor_sub : Str)
    (hn : n.val = members.val.length)
    (hm_len : members.val.length ≤ 2147483647)
    (hp_len : pending.val.length ≤ 2147483647)
    (he_len : extra.val.length ≤ 2147483647) :
    ∀ (k : Nat) (surv : Pion.Array KernelMember) (rem exo : Bool) (so sa : I32) (af : Bool) (ar : MemberRole) (i : I32),
      0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      BatchLoop0Inv members.val pending.val extra.val actor_sub (members.val.take i.val.toNat) surv.val rem exo so sa af ar →
      ∃ surv' rem' exo' so' sa' af' ar',
        p4k_batch_rekey_loop0 n members pending extra actor_sub surv rem exo so sa af ar i =
          ok (surv', rem', exo', so', sa', af', ar', n) ∧
        BatchLoop0Inv members.val pending.val extra.val actor_sub members.val surv'.val rem' exo' so' sa' af' ar' := by
  intro k
  induction k with
  | zero =>
    intro surv rem exo so sa af ar i hi0 hle hk hinv
    have hieq : i = n := i32_ext (by omega)
    subst hieq
    have hb : p4k_batch_rekey_loop0.body i members pending extra actor_sub surv rem exo so sa af ar i =
        ok (.done (surv, rem, exo, so, sa, af, ar, i)) := by
      unfold p4k_batch_rekey_loop0.body
      have hlt : ¬ (i < i) := by intro h; have : i.val < i.val := h; omega
      rw [if_neg hlt]
    unfold p4k_batch_rekey_loop0
    rw [loop_step_done hb]
    have htake : members.val.take i.val.toNat = members.val := List.take_of_length_le (by omega)
    rw [htake] at hinv
    exact ⟨surv, rem, exo, so, sa, af, ar, rfl, hinv⟩
  | succ k ih =>
    intro surv rem exo so sa af ar i hi0 hle hk hinv
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < members.val.length := by omega
    set m := members.val[i.val.toNat]'hi_lt
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
    have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
    have htake_succ : members.val.take (i.val.toNat + 1) = members.val.take i.val.toNat ++ [m] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt]; rfl
    obtain ⟨hsurv, hrem, hexo, hso, hsa, haf, har⟩ := hinv
    have hsurv_len : surv.val.length ≤ i.val.toNat := by
      rw [hsurv]; exact (List.length_filter_le _ _).trans (by simp)
    have hso_le : surv.val.countP (fun x => Rt.eq x.role .Owner) ≤ surv.val.length := List.countP_le_length
    have hsa_le : surv.val.countP (fun x => Rt.eq x.role .Admin) ≤ surv.val.length := List.countP_le_length
    set in_p := pending.val.any (fun s => Rt.eq s m.sub)
    set in_e := extra.val.any (fun s => Rt.eq s m.sub)
    have hin_p_iff : in_p = true ↔ m.sub ∈ pending.val := by
      simp only [in_p, List.any_eq_true, rt_eq_true_iff]
      exact ⟨fun ⟨s, hs, he⟩ => he ▸ hs, fun hm => ⟨m.sub, hm, rfl⟩⟩
    have hin_e_iff : in_e = true ↔ m.sub ∈ extra.val := by
      simp only [in_e, List.any_eq_true, rt_eq_true_iff]
      exact ⟨fun ⟨s, hs, he⟩ => he ▸ hs, fun hm => ⟨m.sub, hm, rfl⟩⟩
    by_cases hdrop : (in_p || in_e) = true
    · have hb : p4k_batch_rekey_loop0.body n members pending extra actor_sub surv rem exo so sa af ar i =
          ok (.cont (surv, true, if in_e && Rt.eq m.role .Owner then true else exo, so, sa, af, ar, Pion.I32.add i 1#i32)) := by
        unfold p4k_batch_rekey_loop0.body
        rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok,
          p4k_str_in_list_eq pending m.sub hp_len, b_ok,
          p4k_str_in_list_eq extra m.sub he_len, b_ok]
        have hd' : (pending.val.any (fun s => Rt.eq s (members.val[i.val.toNat]'hi_lt).sub) ||
            extra.val.any (fun s => Rt.eq s (members.val[i.val.toNat]'hi_lt).sub)) = true := hdrop
        rw [hd', ite_eq_left rfl]
        cases hce : (extra.val.any (fun s => Rt.eq s (members.val[i.val.toNat]'hi_lt).sub) &&
            Rt.eq (members.val[i.val.toNat]'hi_lt).role .Owner)
        · rw [ite_eq_right Bool.false_ne_true, b_ok, b_ok7, ite_eq_right Bool.false_ne_true]
        · rw [ite_eq_left rfl, b_ok, b_ok7, ite_eq_left rfl]
      have hinv1 : BatchLoop0Inv members.val pending.val extra.val actor_sub
          (members.val.take (Pion.I32.add i 1#i32).val.toNat)
          surv.val true (if in_e && Rt.eq m.role .Owner then true else exo) so sa af ar := by
        rw [htoNat, htake_succ]
        refine ⟨?_, ?_, ?_, hso, hsa, haf, har⟩
        · rw [List.filter_append, ← hsurv]; simp only [List.filter_cons, List.filter_nil]; rw [hdrop]; simp
        · constructor
          · intro _; refine ⟨m, by simp, ?_⟩
            simp only [Bool.or_eq_true] at hdrop
            exact hdrop.imp hin_p_iff.1 hin_e_iff.1
          · intro _; rfl
        · constructor
          · intro h
            split at h
            · next he =>
              simp only [Bool.and_eq_true, rt_eq_true_iff] at he
              exact ⟨m, by simp, hin_e_iff.1 he.1, he.2⟩
            · obtain ⟨x, hx, hxe, hxo⟩ := hexo.1 h
              exact ⟨x, List.mem_append_left _ hx, hxe, hxo⟩
          · rintro ⟨x, hx, hxe, hxo⟩
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · split
              · rfl
              · exact hexo.2 ⟨x, hx, hxe, hxo⟩
            · have hcond : (in_e && Rt.eq m.role .Owner) = true := by
                simp [hin_e_iff.2 hxe, hxo, rt_eq_self]
              simp [hcond]
      obtain ⟨surv', rem', exo', so', sa', af', ar', hrec, hinv'⟩ :=
        ih surv true (if in_e && Rt.eq m.role .Owner then true else exo) so sa af ar
          (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega) hinv1
      unfold p4k_batch_rekey_loop0 at hrec ⊢
      rw [loop_step_cont hb, hrec]
      exact ⟨surv', rem', exo', so', sa', af', ar', rfl, hinv'⟩
    · have hdrop_f : (in_p || in_e) = false := by cases h : (in_p || in_e) <;> simp_all
      have hnp : m.sub ∉ pending.val := fun hm => by
        have : in_p = true := hin_p_iff.2 hm; simp [this] at hdrop_f
      have hne : m.sub ∉ extra.val := fun hm => by
        have : in_e = true := hin_e_iff.2 hm; simp [this] at hdrop_f
      let surv1 := Pion.Array.push surv m
      let so1 := if Rt.eq m.role .Owner then Pion.I32.add so 1#i32 else so
      let sa1 := if !Rt.eq m.role .Owner && Rt.eq m.role .Admin then Pion.I32.add sa 1#i32 else sa
      let af1 := if Rt.eq m.sub actor_sub then true else af
      let ar1 := if Rt.eq m.sub actor_sub then m.role else ar
      have hb : p4k_batch_rekey_loop0.body n members pending extra actor_sub surv rem exo so sa af ar i =
          ok (.cont (surv1, rem, exo, so1, sa1, af1, ar1, Pion.I32.add i 1#i32)) := by
        unfold p4k_batch_rekey_loop0.body
        rw [ite_eq_left hlt, arr_get_eq members i hi0 (by omega), b_ok,
          p4k_str_in_list_eq pending m.sub hp_len, b_ok,
          p4k_str_in_list_eq extra m.sub he_len, b_ok]
        have hd' : (pending.val.any (fun s => Rt.eq s (members.val[i.val.toNat]'hi_lt).sub) ||
            extra.val.any (fun s => Rt.eq s (members.val[i.val.toNat]'hi_lt).sub)) = false := hdrop_f
        rw [hd', ite_eq_right Bool.false_ne_true]
        dsimp only [surv1, so1, sa1, af1, ar1]
        cases h1 : Rt.eq (members.val[i.val.toNat]'hi_lt).role .Owner <;>
        cases h2 : Rt.eq (members.val[i.val.toNat]'hi_lt).role .Admin <;>
        cases h3 : Rt.eq (members.val[i.val.toNat]'hi_lt).sub actor_sub
        all_goals
          simp only [m, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, b_ok2]
          rfl
      have hso1_val : so1.val = (surv1.val.countP (fun x => Rt.eq x.role .Owner) : Int) := by
        simp only [so1, surv1, Pion.Array.push, List.countP_append, List.countP_singleton]
        cases hmo : Rt.eq m.role .Owner
        · simp [hso]
        · simp only [↓reduceIte]
          have ha := i32_add_val so 1#i32 (by omega) (by omega)
          omega
      have hsa1_val : sa1.val = (surv1.val.countP (fun x => Rt.eq x.role .Admin) : Int) := by
        simp only [sa1, surv1, Pion.Array.push, List.countP_append, List.countP_singleton]
        cases hmr : m.role
        · have h1 : Rt.eq Pt.droppass_profile4.MemberRole.Owner .Owner = true := rt_eq_self _
          have h2 : Rt.eq Pt.droppass_profile4.MemberRole.Owner .Admin = false := (rt_eq_false_iff _ _).2 (by intro h; cases h)
          simp [h1, h2, hsa]
        · have h1 : Rt.eq Pt.droppass_profile4.MemberRole.Admin .Owner = false := (rt_eq_false_iff _ _).2 (by intro h; cases h)
          have h2 : Rt.eq Pt.droppass_profile4.MemberRole.Admin .Admin = true := rt_eq_self _
          simp only [h1, h2, Bool.not_false, Bool.true_and, ↓reduceIte]
          have ha := i32_add_val sa 1#i32 (by omega) (by omega)
          omega
        · have h1 : Rt.eq Pt.droppass_profile4.MemberRole.Member .Owner = false := (rt_eq_false_iff _ _).2 (by intro h; cases h)
          have h2 : Rt.eq Pt.droppass_profile4.MemberRole.Member .Admin = false := (rt_eq_false_iff _ _).2 (by intro h; cases h)
          simp [h1, h2, hsa]
      have hinv1 : BatchLoop0Inv members.val pending.val extra.val actor_sub
          (members.val.take (Pion.I32.add i 1#i32).val.toNat)
          surv1.val rem exo so1 sa1 af1 ar1 := by
        rw [htoNat, htake_succ]
        refine ⟨?_, ?_, ?_, hso1_val, hsa1_val, ?_, ?_⟩
        · simp only [surv1, Pion.Array.push, List.filter_append, ← hsurv, List.filter_cons, List.filter_nil]
          rw [hdrop_f]; simp
        · constructor
          · intro hr; obtain ⟨x, hx, hxm⟩ := hrem.1 hr; exact ⟨x, List.mem_append_left _ hx, hxm⟩
          · rintro ⟨x, hx, hxm⟩
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hrem.2 ⟨x, hx, hxm⟩
            · rcases hxm with hp | he
              · exact absurd hp hnp
              · exact absurd he hne
        · constructor
          · intro hx; obtain ⟨y, hy, hye, hyo⟩ := hexo.1 hx; exact ⟨y, List.mem_append_left _ hy, hye, hyo⟩
          · rintro ⟨y, hy, hye, hyo⟩
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hexo.2 ⟨y, hy, hye, hyo⟩
            · exact absurd hye hne
        · constructor
          · intro h
            dsimp only [af1] at h
            split at h
            · next heq => exact ⟨m, by simp [surv1, Pion.Array.push], (rt_eq_true_iff _ _).1 heq⟩
            · obtain ⟨x, hx, hxs⟩ := haf.1 h; exact ⟨x, by simp [surv1, Pion.Array.push, hx], hxs⟩
          · rintro ⟨x, hx, hxs⟩
            simp only [surv1, Pion.Array.push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · dsimp only [af1]
              by_cases hma : Rt.eq m.sub actor_sub = true
              · rw [ite_eq_left hma]
              · rw [ite_eq_right hma]; exact haf.2 ⟨x, hx, hxs⟩
            · dsimp only [af1]; rw [ite_eq_left ((rt_eq_true_iff _ _).2 hxs)]
        · intro h
          dsimp only [af1] at h
          dsimp only [ar1]
          split at h
          · next heq =>
            rw [ite_eq_left heq]
            exact ⟨m, by simp [surv1, Pion.Array.push], (rt_eq_true_iff _ _).1 heq, rfl⟩
          · next hneq =>
            rw [ite_eq_right hneq]
            obtain ⟨x, hx, hxs, hxr⟩ := har h
            exact ⟨x, by simp [surv1, Pion.Array.push, hx], hxs, hxr⟩
      obtain ⟨surv', rem', exo', so', sa', af', ar', hrec, hinv'⟩ :=
        ih surv1 rem exo so1 sa1 af1 ar1
          (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega) hinv1
      unfold p4k_batch_rekey_loop0 at hrec ⊢
      rw [loop_step_cont hb, hrec]
      exact ⟨surv', rem', exo', so', sa', af', ar', rfl, hinv'⟩

-- Loop 1 exact specification (promotion of `promote_owner_sub` to `.Owner`)
def BatchLoop1Inv (survivors : List KernelMember) (has_promote : Bool) (promo_sub : Str)
    (pref : List KernelMember) (fm : List KernelMember) (pf : Bool) (fo : I32) : Prop :=
  fm = pref.map (fun s =>
    if has_promote && Rt.eq s.sub promo_sub then
      Pt.droppass_profile4.KernelMember.mk s.sub .Owner s.enc_pk_hash s.sign_pk_hash s.recovery_sign_pk_hash
    else s) ∧
  (pf = true ↔ has_promote = true ∧ ∃ s ∈ pref, s.sub = promo_sub) ∧
  fo.val = (fm.countP (fun m => Rt.eq m.role .Owner) : Int)

theorem batch_rekey_loop1_spec
    (sn : I32) (survivors : Pion.Array KernelMember) (has_promote : Bool) (promo_sub : Str)
    (hsn : sn.val = survivors.val.length) (hs_len : survivors.val.length ≤ 2147483647) :
    ∀ (k : Nat) (fm : Pion.Array KernelMember) (pf : Bool) (fo j : I32),
      0 ≤ j.val → j.val ≤ sn.val → sn.val - j.val = k →
      BatchLoop1Inv survivors.val has_promote promo_sub (survivors.val.take j.val.toNat) fm.val pf fo →
      ∃ fm' pf' fo',
        p4k_batch_rekey_loop1 sn survivors has_promote promo_sub fm pf fo j = ok (fm', pf', fo', sn) ∧
        BatchLoop1Inv survivors.val has_promote promo_sub survivors.val fm'.val pf' fo' := by
  intro k
  induction k with
  | zero =>
    intro fm pf fo j hj0 hle hk hinv
    have hjeq : j = sn := i32_ext (by omega)
    subst hjeq
    have hb : p4k_batch_rekey_loop1.body j survivors has_promote promo_sub fm pf fo j =
        ok (.done (fm, pf, fo, j)) := by
      unfold p4k_batch_rekey_loop1.body
      have hlt : ¬ (j < j) := by intro h; have : j.val < j.val := h; omega
      rw [if_neg hlt]
    unfold p4k_batch_rekey_loop1
    rw [loop_step_done hb]
    have htake : survivors.val.take j.val.toNat = survivors.val := List.take_of_length_le (by omega)
    rw [htake] at hinv
    exact ⟨fm, pf, fo, rfl, hinv⟩
  | succ k ih =>
    intro fm pf fo j hj0 hle hk hinv
    have hlt : j < sn := by show j.val < sn.val; omega
    have hj_lt : j.val.toNat < survivors.val.length := by omega
    set s := survivors.val[j.val.toNat]'hj_lt
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hj1 : (Pion.I32.add j 1#i32).val = j.val + 1 := i32_add_val j 1#i32 (by omega) (by omega)
    have htoNat : (Pion.I32.add j 1#i32).val.toNat = j.val.toNat + 1 := by omega
    have htake_succ : survivors.val.take (j.val.toNat + 1) = survivors.val.take j.val.toNat ++ [s] :=
      List.take_add_one (l := survivors.val) (i := j.val.toNat) |> fun h => by
        rw [h, List.getElem?_eq_getElem hj_lt]; rfl
    obtain ⟨hfm, hpf, hfo⟩ := hinv
    have hfm_len : fm.val.length = j.val.toNat := by rw [hfm, List.length_map, List.length_take]; omega
    have hfo_le : fm.val.countP (fun x => Rt.eq x.role .Owner) ≤ fm.val.length := List.countP_le_length
    by_cases hpr : (has_promote && Rt.eq s.sub promo_sub) = true
    · have ⟨hhp, hps⟩ : has_promote = true ∧ s.sub = promo_sub := by
        simp only [Bool.and_eq_true, rt_eq_true_iff] at hpr; exact hpr
      let s' := Pt.droppass_profile4.KernelMember.mk s.sub .Owner s.enc_pk_hash s.sign_pk_hash s.recovery_sign_pk_hash
      let fm1 := Pion.Array.push fm s'
      let fo1 := Pion.I32.add fo 1#i32
      have hb : p4k_batch_rekey_loop1.body sn survivors has_promote promo_sub fm pf fo j =
          ok (.cont (fm1, true, fo1, Pion.I32.add j 1#i32)) := by
        unfold p4k_batch_rekey_loop1.body
        rw [ite_eq_left hlt, arr_get_eq survivors j hj0 (by omega), b_ok]
        have hpr' : (has_promote && Rt.eq (survivors.val[j.val.toNat]'hj_lt).sub promo_sub) = true := hpr
        rw [hpr', ite_eq_left rfl, b_ok3]
      have hfo1_val : fo1.val = (fm1.val.countP (fun x => Rt.eq x.role .Owner) : Int) := by
        simp only [fo1, fm1, s', Pion.Array.push, List.countP_append, List.countP_singleton, rt_eq_self, ↓reduceIte]
        have ha := i32_add_val fo 1#i32 (by omega) (by omega)
        omega
      have hinv1 : BatchLoop1Inv survivors.val has_promote promo_sub
          (survivors.val.take (Pion.I32.add j 1#i32).val.toNat) fm1.val true fo1 := by
        rw [htoNat, htake_succ]
        refine ⟨?_, ?_, hfo1_val⟩
        · simp only [fm1, s', Pion.Array.push, List.map_append, ← hfm, List.map_singleton, hpr, ↓reduceIte]
        · exact ⟨fun _ => ⟨hhp, s, by simp, hps⟩, fun _ => rfl⟩
      obtain ⟨fm', pf', fo', hrec, hinv'⟩ :=
        ih fm1 true fo1 (Pion.I32.add j 1#i32) (by omega) (by omega) (by omega) hinv1
      unfold p4k_batch_rekey_loop1 at hrec ⊢
      rw [loop_step_cont hb, hrec]
      exact ⟨fm', pf', fo', rfl, hinv'⟩
    · have hpr_f : (has_promote && Rt.eq s.sub promo_sub) = false := by
        cases h : (has_promote && Rt.eq s.sub promo_sub) <;> simp_all
      let fm1 := Pion.Array.push fm s
      let fo1 := if Rt.eq s.role .Owner then Pion.I32.add fo 1#i32 else fo
      have hb : p4k_batch_rekey_loop1.body sn survivors has_promote promo_sub fm pf fo j =
          ok (.cont (fm1, pf, fo1, Pion.I32.add j 1#i32)) := by
        unfold p4k_batch_rekey_loop1.body
        rw [ite_eq_left hlt, arr_get_eq survivors j hj0 (by omega), b_ok]
        have hpr' : (has_promote && Rt.eq (survivors.val[j.val.toNat]'hj_lt).sub promo_sub) = false := hpr_f
        rw [hpr', ite_eq_right Bool.false_ne_true]
        dsimp only [fm1, fo1]
        cases hso : Rt.eq (survivors.val[j.val.toNat]'hj_lt).role .Owner
        · rw [ite_eq_right Bool.false_ne_true, b_ok, b_ok3, ite_eq_right Bool.false_ne_true]
        · rw [ite_eq_left rfl, b_ok, b_ok3, ite_eq_left rfl]
      have hfo1_val : fo1.val = (fm1.val.countP (fun x => Rt.eq x.role .Owner) : Int) := by
        simp only [fo1, fm1, Pion.Array.push, List.countP_append, List.countP_singleton]
        cases hso : Rt.eq s.role .Owner
        · simp [hfo]
        · simp only [↓reduceIte]
          have ha := i32_add_val fo 1#i32 (by omega) (by omega)
          omega
      have hinv1 : BatchLoop1Inv survivors.val has_promote promo_sub
          (survivors.val.take (Pion.I32.add j 1#i32).val.toNat) fm1.val pf fo1 := by
        rw [htoNat, htake_succ]
        refine ⟨?_, ?_, hfo1_val⟩
        · simp only [fm1, Pion.Array.push, List.map_append, ← hfm, List.map_singleton, hpr_f, Bool.false_eq_true, ↓reduceIte]
        · constructor
          · intro h; obtain ⟨hhp, x, hx, hxs⟩ := hpf.1 h; exact ⟨hhp, x, List.mem_append_left _ hx, hxs⟩
          · rintro ⟨hhp, x, hx, hxs⟩
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hpf.2 ⟨hhp, x, hx, hxs⟩
            · simp [hhp, hxs, rt_eq_self] at hpr_f
      obtain ⟨fm', pf', fo', hrec, hinv'⟩ :=
        ih fm1 pf fo1 (Pion.I32.add j 1#i32) (by omega) (by omega) (by omega) hinv1
      unfold p4k_batch_rekey_loop1 at hrec ⊢
      rw [loop_step_cont hb, hrec]
      exact ⟨fm', pf', fo', rfl, hinv'⟩

-- Loop 2 specification (historical epoch key retention strictly for survivors)
theorem batch_rekey_loop2_spec
    (ekn : I32) (epoch_keys : Pion.Array KernelEpochKeyRef) (key_epoch : U64)
    (final_members : Pion.Array KernelMember)
    (hekn : ekn.val = epoch_keys.val.length)
    (hek_len : epoch_keys.val.length ≤ 2147483647)
    (hfm_len : final_members.val.length ≤ 2147483647) :
    ∀ (k : Nat) (nk : Pion.Array KernelEpochKeyRef) (idx : I32),
      0 ≤ idx.val → idx.val ≤ ekn.val → ekn.val - idx.val = k →
      ∃ nk', p4k_batch_rekey_loop2 ekn epoch_keys key_epoch final_members nk idx = ok (nk', ekn) ∧
        (∀ wk ∈ nk'.val, wk ∈ nk.val ∨
          (wk ∈ epoch_keys.val.drop idx.val.toNat ∧ wk.epoch.val ≤ key_epoch.val ∧
            ∃ s ∈ final_members.val, s.sub = wk.sub)) ∧
        (∀ wk ∈ nk.val, wk ∈ nk'.val) ∧
        (∀ wk ∈ epoch_keys.val.drop idx.val.toNat, wk.epoch.val ≤ key_epoch.val →
          (∃ s ∈ final_members.val, s.sub = wk.sub) → wk ∈ nk'.val) := by
  intro k
  induction k with
  | zero =>
    intro nk idx hi0 hle hk
    have hieq : idx = ekn := i32_ext (by omega)
    subst hieq
    have hb : p4k_batch_rekey_loop2.body idx epoch_keys key_epoch final_members nk idx =
        ok (.done (nk, idx)) := by
      unfold p4k_batch_rekey_loop2.body
      have hlt : ¬ (idx < idx) := by intro h; have : idx.val < idx.val := h; omega
      rw [if_neg hlt]
    unfold p4k_batch_rekey_loop2
    rw [loop_step_done hb]
    have hdrop : epoch_keys.val.drop idx.val.toNat = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨nk, rfl, fun wk h => .inl h, fun _ h => h, fun wk h => by rw [hdrop] at h; cases h⟩
  | succ k ih =>
    intro nk idx hi0 hle hk
    have hlt : idx < ekn := by show idx.val < ekn.val; omega
    have hi_lt : idx.val.toNat < epoch_keys.val.length := by omega
    set wk := epoch_keys.val[idx.val.toNat]'hi_lt
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add idx 1#i32).val = idx.val + 1 := i32_add_val idx 1#i32 (by omega) (by omega)
    have htoNat : (Pion.I32.add idx 1#i32).val.toNat = idx.val.toNat + 1 := by omega
    have hdrop_cons : epoch_keys.val.drop idx.val.toNat = wk :: epoch_keys.val.drop (idx.val.toNat + 1) :=
      List.drop_eq_getElem_cons hi_lt
    by_cases hle_ep : wk.epoch.val ≤ key_epoch.val
    · have hle_dec : decide (wk.epoch <= key_epoch) = true := by
        have : wk.epoch <= key_epoch := hle_ep; simp [this]
      obtain ⟨fidx, hff, hsf⟩ := p4k_find_member_index_spec final_members wk.sub hfm_len
      by_cases hfge : 0 ≤ fidx.val
      · rw [if_pos hfge] at hsf
        have hfge_dec : decide (fidx >= 0#i32) = true := by
          have : fidx >= 0#i32 := by show (0#i32 : I32).val ≤ fidx.val; simp; omega
          simp [this]
        have hb : p4k_batch_rekey_loop2.body ekn epoch_keys key_epoch final_members nk idx =
            ok (.cont (Pion.Array.push nk wk, Pion.I32.add idx 1#i32)) := by
          unfold p4k_batch_rekey_loop2.body
          rw [if_pos hlt, arr_get_eq epoch_keys idx hi0 (by omega), b_ok,
            if_pos hle_dec, hff, b_ok, b_ok, if_pos hfge_dec]
        obtain ⟨nk', hrec, h1, h2, h3⟩ := ih (Pion.Array.push nk wk) (Pion.I32.add idx 1#i32) (by omega) (by omega) (by omega)
        rw [htoNat] at h1 h3
        unfold p4k_batch_rekey_loop2 at hrec ⊢
        rw [loop_step_cont hb, hrec]
        refine ⟨nk', rfl, ?_, ?_, ?_⟩
        · intro x hx
          rcases h1 x hx with hpush | ⟨hmem, hep, hs⟩
          · simp only [Pion.Array.push, List.mem_append, List.mem_singleton] at hpush
            rcases hpush with hnk | rfl
            · exact .inl hnk
            · exact .inr ⟨by rw [hdrop_cons]; exact List.mem_cons_self, hle_ep,
                final_members.val[fidx.val.toNat]'(by omega), List.getElem_mem (by omega), hsf.2 (by omega)⟩
          · exact .inr ⟨by rw [hdrop_cons]; exact List.mem_cons_of_mem _ hmem, hep, hs⟩
        · intro x hx; exact h2 x (by simp [Pion.Array.push, hx])
        · intro x hx hep hs
          rw [hdrop_cons] at hx
          rcases List.mem_cons.1 hx with rfl | htail
          · exact h2 wk (by simp [Pion.Array.push])
          · exact h3 x htail hep hs
      · rw [if_neg hfge] at hsf
        have hfge_dec : decide (fidx >= 0#i32) = false := by
          have : ¬ (fidx >= 0#i32) := by intro h; have : (0#i32 : I32).val ≤ fidx.val := h; simp at this; omega
          simp [this]
        have hb : p4k_batch_rekey_loop2.body ekn epoch_keys key_epoch final_members nk idx =
            ok (.cont (nk, Pion.I32.add idx 1#i32)) := by
          unfold p4k_batch_rekey_loop2.body
          rw [ite_eq_left hlt, arr_get_eq epoch_keys idx hi0 (by omega), b_ok,
            ite_eq_left hle_dec, hff, b_ok, b_ok, hfge_dec, ite_eq_right Bool.false_ne_true]
        obtain ⟨nk', hrec, h1, h2, h3⟩ := ih nk (Pion.I32.add idx 1#i32) (by omega) (by omega) (by omega)
        rw [htoNat] at h1 h3
        unfold p4k_batch_rekey_loop2 at hrec ⊢
        rw [loop_step_cont hb, hrec]
        refine ⟨nk', rfl, ?_, h2, ?_⟩
        · intro x hx
          rcases h1 x hx with hnk | ⟨hmem, hep, hs⟩
          · exact .inl hnk
          · exact .inr ⟨by rw [hdrop_cons]; exact List.mem_cons_of_mem _ hmem, hep, hs⟩
        · intro x hx hep hs
          rw [hdrop_cons] at hx
          rcases List.mem_cons.1 hx with rfl | htail
          · obtain ⟨s, hsm, hss⟩ := hs; exact absurd hss (hsf s hsm)
          · exact h3 x htail hep hs
    · have hle_dec : decide (wk.epoch <= key_epoch) = false := by
        have : ¬ (wk.epoch <= key_epoch) := hle_ep; simp [this]
      have hb : p4k_batch_rekey_loop2.body ekn epoch_keys key_epoch final_members nk idx =
          ok (.cont (nk, Pion.I32.add idx 1#i32)) := by
        unfold p4k_batch_rekey_loop2.body
        rw [ite_eq_left hlt, arr_get_eq epoch_keys idx hi0 (by omega), b_ok,
          hle_dec, ite_eq_right Bool.false_ne_true, b_ok, ite_eq_right Bool.false_ne_true]
      obtain ⟨nk', hrec, h1, h2, h3⟩ := ih nk (Pion.I32.add idx 1#i32) (by omega) (by omega) (by omega)
      rw [htoNat] at h1 h3
      unfold p4k_batch_rekey_loop2 at hrec ⊢
      rw [loop_step_cont hb, hrec]
      refine ⟨nk', rfl, ?_, h2, ?_⟩
      · intro x hx
        rcases h1 x hx with hnk | ⟨hmem, hep, hs⟩
        · exact .inl hnk
        · exact .inr ⟨by rw [hdrop_cons]; exact List.mem_cons_of_mem _ hmem, hep, hs⟩
      · intro x hx hep hs
        rw [hdrop_cons] at hx
        rcases List.mem_cons.1 hx with rfl | htail
        · exact absurd hep hle_ep
        · exact h3 x htail hep hs

-- Loop 3 exact specification (fresh next_epoch keys strictly for final_members)
theorem batch_rekey_loop3_eq
    (fn_len : I32) (final_members : Pion.Array KernelMember) (next_epoch : U64)
    (hfn : fn_len.val = final_members.val.length) (hfm_len : final_members.val.length ≤ 2147483647) :
    ∀ (k : Nat) (nk : Pion.Array KernelEpochKeyRef) (mi : I32),
      0 ≤ mi.val → mi.val ≤ fn_len.val → fn_len.val - mi.val = k →
      p4k_batch_rekey_loop3 fn_len final_members next_epoch nk mi =
        ok (⟨nk.val ++ (final_members.val.drop mi.val.toNat).map (fun m =>
          Pt.droppass_profile4.KernelEpochKeyRef.mk m.sub next_epoch)⟩, fn_len) := by
  intro k
  induction k with
  | zero =>
    intro nk mi hi0 hle hk
    have hieq : mi = fn_len := i32_ext (by omega)
    subst hieq
    have hb : p4k_batch_rekey_loop3.body mi final_members next_epoch nk mi = ok (.done (nk, mi)) := by
      unfold p4k_batch_rekey_loop3.body
      have hlt : ¬ (mi < mi) := by intro h; have : mi.val < mi.val := h; omega
      rw [if_neg hlt]
    have hdrop : final_members.val.drop mi.val.toNat = [] := List.drop_eq_nil_of_le (by omega)
    unfold p4k_batch_rekey_loop3
    rw [loop_step_done hb]; simp [hdrop]
  | succ k ih =>
    intro nk mi hi0 hle hk
    have hlt : mi < fn_len := by show mi.val < fn_len.val; omega
    have hi_lt : mi.val.toNat < final_members.val.length := by omega
    have hb : p4k_batch_rekey_loop3.body fn_len final_members next_epoch nk mi =
        ok (.cont (Pion.Array.push nk (Pt.droppass_profile4.KernelEpochKeyRef.mk final_members.val[mi.val.toNat].sub next_epoch),
          Pion.I32.add mi 1#i32)) := by
      unfold p4k_batch_rekey_loop3.body
      rw [if_pos hlt, arr_get_eq final_members mi hi0 (by omega), b_ok]
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add mi 1#i32).val = mi.val + 1 := i32_add_val mi 1#i32 (by omega) (by omega)
    have htoNat : (Pion.I32.add mi 1#i32).val.toNat = mi.val.toNat + 1 := by omega
    have hdrop_cons : final_members.val.drop mi.val.toNat =
        final_members.val[mi.val.toNat] :: final_members.val.drop (mi.val.toNat + 1) :=
      List.drop_eq_getElem_cons hi_lt
    have hrec := ih (Pion.Array.push nk (Pt.droppass_profile4.KernelEpochKeyRef.mk final_members.val[mi.val.toNat].sub next_epoch))
      (Pion.I32.add mi 1#i32) (by omega) (by omega) (by omega)
    rw [htoNat] at hrec
    unfold p4k_batch_rekey_loop3 at hrec ⊢
    rw [loop_step_cont hb, hrec]
    congr 1
    simp only [Pion.Array.push, hdrop_cons, List.append_assoc, List.singleton_append, List.map_cons]

-- ============================================================================
-- MASTER SAFETY THEOREM: Atomic Batch Removal, Zero Leakage, History & Role Guards
-- ============================================================================

theorem batch_rekey_master_safety
    (key_epoch manifest_rev : U64)
    (members : Pion.Array KernelMember)
    (pending_removals extra_removals : Pion.Array Str)
    (pins : Pion.Array PinnedMemberKey)
    (epoch_keys : Pion.Array KernelEpochKeyRef)
    (actor_sub : Str) (has_promote : Bool) (promote_owner_sub : Str)
    (plan : KernelBatchRekeyPlan) (final_members : Pion.Array KernelMember)
    (next_keys : Pion.Array KernelEpochKeyRef)
    (hm_len : members.val.length ≤ 2147483647)
    (hpr_len : pending_removals.val.length ≤ 2147483647)
    (her_len : extra_removals.val.length ≤ 2147483647)
    (hp_len : pins.val.length ≤ 2147483647)
    (hek_len : epoch_keys.val.length ≤ 2147483647)
    (hok : p4k_batch_remove_and_rekey key_epoch manifest_rev members pending_removals extra_removals
      pins epoch_keys actor_sub has_promote promote_owner_sub = ok (.Ok (plan, final_members, next_keys))) :
    -- 1. Strict epoch & manifest_rev increment, and rekey_pending cleared
    plan.next_epoch.val = key_epoch.val + 1 ∧
    plan.next_manifest_rev.val = manifest_rev.val + 1 ∧
    plan.rekey_pending = false ∧
    -- 2. Never produces zero Owners
    (∃ o ∈ final_members.val, o.role = .Owner) ∧
    -- 3. Zero leakage: NO key in `next_keys` belongs to ANY removed member
    (∀ wk ∈ next_keys.val, wk.sub ∉ pending_removals.val ∧ wk.sub ∉ extra_removals.val) ∧
    -- 4. Zero leakage to unpinned unknown members: EVERY key in `next_keys` is strictly pinned
    (∀ wk ∈ next_keys.val, ∃ pin ∈ pins.val, pin.sub = wk.sub) ∧
    -- 5. Every surviving member receives a fresh key for `plan.next_epoch`
    (∀ s ∈ final_members.val, Pt.droppass_profile4.KernelEpochKeyRef.mk s.sub plan.next_epoch ∈ next_keys.val) ∧
    -- 6. Survivor historical readability preserved for all epochs ≤ key_epoch
    (∀ wk ∈ epoch_keys.val, wk.epoch.val ≤ key_epoch.val →
      (∃ s ∈ final_members.val, s.sub = wk.sub) → wk ∈ next_keys.val) ∧
    -- 7. Role guards: if `extra_removals` is non-empty, actor is NOT `.Member`, and if actor is `.Admin`,
    --    no active `.Owner` was in `extra_removals`
    (extra_removals.val ≠ [] →
      ∃ a ∈ members.val, a.sub = actor_sub ∧ a.role ≠ .Member ∧
        (a.role = .Admin → ∀ m ∈ members.val, m.sub ∈ extra_removals.val → m.role ≠ .Owner)) := by
  unfold p4k_batch_remove_and_rekey at hok
  split at hok; · exact (ok_err_ne_ok hok).elim
  next hno_ovf =>
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hno_ovf
    have hke_lt : key_epoch.val + 1 < 2 ^ 64 := by
      have hne : key_epoch ≠ 18446744073709551615#u64 := hno_ovf.1
      have hbound : key_epoch.val < 2 ^ 64 := key_epoch.bv.isLt
      have hval_ne : key_epoch.val ≠ 18446744073709551615 := by
        intro heq; apply hne
        cases key_epoch; congr; exact BitVec.eq_of_toNat_eq heq
      omega
    have hmr_lt : manifest_rev.val + 1 < 2 ^ 64 := by
      have hne : manifest_rev ≠ 18446744073709551615#u64 := hno_ovf.2
      have hbound : manifest_rev.val < 2 ^ 64 := manifest_rev.bv.isLt
      have hval_ne : manifest_rev.val ≠ 18446744073709551615 := by
        intro heq; apply hne
        cases manifest_rev; congr; exact BitVec.eq_of_toNat_eq heq
      omega
    obtain ⟨pr, hpin, hok⟩ := bind_eq_ok hok
    cases pr with
    | Err _ => exact (ok_err_ne_ok hok).elim
    | Ok u =>
      cases u
      have hall_pinned : AllStrictlyPinned pins.val members.val :=
        all_members_strictly_pinned_sound pins members hp_len hm_len hpin
      obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq members hm_len
      rw [hlen_eq, b_ok] at hok
      have h0v : (0#i32 : I32).val = 0 := by simp
      have hinit0 : BatchLoop0Inv members.val pending_removals.val extra_removals.val actor_sub
          (members.val.take (0#i32 : I32).val.toNat) (Pion.Array.ofList [] : Pion.Array KernelMember).val
          false false 0#i32 0#i32 false .Member := by
        simp [BatchLoop0Inv, Pion.Array.ofList]
      obtain ⟨surv, rem, exo, so, sa, af, ar, hl0, hinv0⟩ :=
        batch_rekey_loop0_spec n members pending_removals extra_removals actor_sub hn hm_len hpr_len her_len
          members.val.length (Pion.Array.ofList []) false false 0#i32 0#i32 false .Member 0#i32
          (by omega) (by omega) (by omega) hinit0
      rw [hl0, b_ok8] at hok
      by_cases hrem_f : (!rem) = true
      · rw [ite_eq_left hrem_f] at hok; exact (ok_err_ne_ok hok).elim
      rw [ite_eq_right hrem_f] at hok
      have hsurv_len : surv.val.length ≤ 2147483647 := by
        rw [hinv0.1]; exact (List.length_filter_le _ _).trans hm_len
      obtain ⟨sl, hsl, hsl_eq⟩ := arr_len_eq surv hsurv_len
      rw [hsl_eq, b_ok] at hok
      by_cases hsl0 : (sl == 0#i32) = true
      · rw [ite_eq_left hsl0] at hok; exact (ok_err_ne_ok hok).elim
      rw [ite_eq_right hsl0] at hok
      by_cases haf_f : (!af) = true
      · rw [ite_eq_left haf_f] at hok; exact (ok_err_ne_ok hok).elim
      rw [ite_eq_right haf_f] at hok
      have haf_eq : af = true := by
        cases haf : af
        · rw [haf] at haf_f; exact absurd rfl haf_f
        · rfl
      obtain ⟨el, hel, hel_eq⟩ := arr_len_eq extra_removals her_len
      rw [hel_eq, b_ok] at hok
      by_cases hextra_err : (if decide (el > 0#i32) then
          Rt.eq ar .Member || (Rt.eq ar .Admin && exo)
        else false) = true
      · rw [ite_eq_left hextra_err] at hok; exact (ok_err_ne_ok hok).elim
      rw [ite_eq_right hextra_err] at hok
      by_cases htier_err : (if decide (so > 0#i32) then
          Rt.eq ar .Member || has_promote
        else
          (decide (sa > 0#i32) && Rt.eq ar .Member) || !has_promote) = true
      · rw [ite_eq_left htier_err] at hok; exact (ok_err_ne_ok hok).elim
      rw [ite_eq_right htier_err, b_ok] at hok
      have hinit1 : BatchLoop1Inv surv.val has_promote promote_owner_sub
          (surv.val.take (0#i32 : I32).val.toNat) (Pion.Array.ofList [] : Pion.Array KernelMember).val false 0#i32 := by
        simp [BatchLoop1Inv, Pion.Array.ofList]
      obtain ⟨fm, pf, fo, hl1, hinv1⟩ :=
        batch_rekey_loop1_spec sl surv has_promote promote_owner_sub hsl hsurv_len
          surv.val.length (Pion.Array.ofList []) false 0#i32 0#i32 (by omega) (by omega) (by omega) hinit1
      rw [hl1, b_ok4] at hok
      by_cases hpromo_err : (has_promote && !pf) = true
      · rw [ite_eq_left hpromo_err] at hok; exact (ok_err_ne_ok hok).elim
      rw [ite_eq_right hpromo_err] at hok
      by_cases hfo0 : (fo == 0#i32) = true
      · rw [ite_eq_left hfo0] at hok; exact (ok_err_ne_ok hok).elim
      rw [ite_eq_right hfo0] at hok
      have hfm_len : fm.val.length ≤ 2147483647 := by
        rw [hinv1.1, List.length_map]; exact hsurv_len
      obtain ⟨ekn, hekn, hekn_eq⟩ := arr_len_eq epoch_keys hek_len
      rw [hekn_eq, b_ok] at hok
      obtain ⟨nk1, hl2, h2_in, _, h2_keep⟩ :=
        batch_rekey_loop2_spec ekn epoch_keys key_epoch fm hekn hek_len hfm_len
          epoch_keys.val.length (Pion.Array.ofList []) 0#i32 (by omega) (by omega) (by omega)
      rw [hl2, b_ok2] at hok
      obtain ⟨fnl, hfnl, hfnl_eq⟩ := arr_len_eq fm hfm_len
      rw [hfnl_eq, b_ok] at hok
      rw [batch_rekey_loop3_eq fnl fm (Pion.U64.add key_epoch 1#u64) hfnl hfm_len
        fm.val.length nk1 0#i32 (by omega) (by omega) (by omega), b_ok2] at hok
      have hEq := ok_ok_inj hok
      injection hEq with hplan hpair
      injection hpair with hfm_eq hnk_eq
      subst hplan; subst hfm_eq; subst hnk_eq
      have hdrop0_fm : fm.val.drop (0#i32 : I32).val.toNat = fm.val := by simp
      have hdrop0_ek : epoch_keys.val.drop (0#i32 : I32).val.toNat = epoch_keys.val := by simp
      rw [hdrop0_fm]
      rw [hdrop0_ek] at h2_in h2_keep
      -- Every member of `fm.val` corresponds to a survivor in `surv.val` with the same `sub`
      have hfm_sub_surv : ∀ s ∈ fm.val, ∃ m ∈ members.val, m.sub = s.sub ∧
          m.sub ∉ pending_removals.val ∧ m.sub ∉ extra_removals.val := by
        intro s hs
        rw [hinv1.1] at hs
        obtain ⟨orig, horig, rfl⟩ := List.mem_map.1 hs
        have horig_sub : (if has_promote && Rt.eq orig.sub promote_owner_sub then
            Pt.droppass_profile4.KernelMember.mk orig.sub .Owner orig.enc_pk_hash orig.sign_pk_hash orig.recovery_sign_pk_hash
            else orig).sub = orig.sub := by
          cases (has_promote && Rt.eq orig.sub promote_owner_sub) <;> rfl
        rw [hinv0.1] at horig
        obtain ⟨hm_mem, hfilt⟩ := List.mem_filter.1 horig
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false, rt_eq_true_iff] at hfilt
        refine ⟨orig, hm_mem, horig_sub.symm, ?_, ?_⟩
        · intro hp; exact hfilt.1 orig.sub hp rfl
        · intro he; exact hfilt.2 orig.sub he rfl
      -- Every key in next_keys belongs to some `s ∈ fm.val`
      have hnk_in_fm : ∀ wk ∈ nk1.val ++ fm.val.map (fun m => Pt.droppass_profile4.KernelEpochKeyRef.mk m.sub (Pion.U64.add key_epoch 1#u64)),
          ∃ s ∈ fm.val, s.sub = wk.sub := by
        intro wk hwk
        rcases List.mem_append.1 hwk with h1 | h2
        · rcases h2_in wk h1 with hnil | ⟨_, _, hs⟩
          · simp [Pion.Array.ofList] at hnil
          · exact hs
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h2
          exact ⟨s, hs, rfl⟩
      -- Owner exists in `fm.val` because `fo != 0`
      have hhas_ow : ∃ o ∈ fm.val, o.role = .Owner := by
        have hfo_ne0 : fo.val ≠ 0 := by
          intro h0; apply hfo0
          simp only [beq_iff_eq]
          cases fo; congr; exact BitVec.eq_of_toInt_eq h0
        have hcnt_pos : 0 < fm.val.countP (fun m => Rt.eq m.role .Owner) := by
          have := hinv1.2.2; omega
        obtain ⟨o, ho, hor⟩ := List.countP_pos_iff.1 hcnt_pos
        exact ⟨o, ho, (rt_eq_true_iff _ _).1 hor⟩
      refine ⟨u64_add_val key_epoch 1#u64 hke_lt, u64_add_val manifest_rev 1#u64 hmr_lt, rfl,
        hhas_ow, ?_, ?_, ?_, ?_, ?_⟩
      · -- Zero leakage to removed members
        intro wk hwk
        obtain ⟨s, hs, hsub⟩ := hnk_in_fm wk hwk
        obtain ⟨m, _, hms, hnp, hne⟩ := hfm_sub_surv s hs
        rw [← hsub, ← hms]; exact ⟨hnp, hne⟩
      · -- Zero leakage to unpinned unknown members
        intro wk hwk
        obtain ⟨s, hs, hsub⟩ := hnk_in_fm wk hwk
        obtain ⟨m, hm_mem, hms, _, _⟩ := hfm_sub_surv s hs
        obtain ⟨pin, hp_mem, hp_sub, _⟩ := hall_pinned m hm_mem
        exact ⟨pin, hp_mem, hp_sub.trans (hms.trans hsub)⟩
      · -- Every survivor receives new epoch key
        intro s hs
        exact List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩)
      · -- Historical readability preserved for survivors
        intro wk hwk hep hs
        exact List.mem_append_left _ (h2_keep wk hwk hep hs)
      · -- Role guards for extra_removals
        intro hex_ne
        have hel_pos : el > 0#i32 := by
          show (0#i32 : I32).val < el.val
          have hne0 : extra_removals.val.length ≠ 0 := fun h => hex_ne (List.eq_nil_of_length_eq_zero h)
          omega
        have hdec_pos : decide (el > 0#i32) = true := by simp [hel_pos]
        rw [ite_eq_left hdec_pos] at hextra_err
        simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, not_and] at hextra_err
        obtain ⟨a, ha_surv, ha_sub, ha_role⟩ := hinv0.2.2.2.2.2.2 haf_eq
        rw [hinv0.1] at ha_surv
        have ha_mem : a ∈ members.val := (List.mem_filter.1 ha_surv).1
        refine ⟨a, ha_mem, ha_sub, ?_, ?_⟩
        · intro hmem
          rw [hmem] at ha_role
          exact hextra_err.1 ((rt_eq_true_iff _ _).2 ha_role.symm)
        · intro hadm m hm_m hm_ex hm_ow
          rw [hadm] at ha_role
          have hexo_true : exo = true := hinv0.2.2.1.2 ⟨m, hm_m, hm_ex, hm_ow⟩
          exact hextra_err.2 ((rt_eq_true_iff _ _).2 ha_role.symm) hexo_true

-- ============================================================================
-- MASTER LIVENESS THEOREM: SUCCESSION EXISTS UNDER 1..N `pending_removals`
-- (PRECONDITION: ALL MEMBERS—INCLUDING REMOVED ONES—MATCH `pins`,
--  AND AT LEAST ONE PINNED SURVIVOR REMAINS; MANIFEST SIZE LIMITS ARE EXTERNAL)
-- ============================================================================

theorem batch_rekey_liveness_no_permanent_freeze
    (key_epoch manifest_rev : U64)
    (members : Pion.Array KernelMember)
    (pending_removals : Pion.Array Str)
    (pins : Pion.Array PinnedMemberKey)
    (epoch_keys : Pion.Array KernelEpochKeyRef)
    (hke_lt : key_epoch.val + 1 < 2 ^ 64)
    (hmr_lt : manifest_rev.val + 1 < 2 ^ 64)
    (hm_len : members.val.length ≤ 2147483647)
    (hpr_len : pending_removals.val.length ≤ 2147483647)
    (hp_len : pins.val.length ≤ 2147483647)
    (hek_len : epoch_keys.val.length ≤ 2147483647)
    (hu : UniqueMemberSubs members.val)
    (hup : UniquePinSubs pins.val)
    (hall_pinned : AllStrictlyPinned pins.val members.val)
    -- At least 1 member departed (1..N members in pending_removals, possibly ALL Owners & ALL Admins)
    (hdeparted : ∃ r ∈ members.val, r.sub ∈ pending_removals.val)
    -- At least 1 member survives
    (hsurvivor : ∃ s ∈ members.val, s.sub ∉ pending_removals.val) :
    ∃ (actor_sub : Str) (has_promote : Bool) (promote_owner_sub : Str)
      (plan : KernelBatchRekeyPlan) (final_members : Pion.Array KernelMember)
      (next_keys : Pion.Array KernelEpochKeyRef),
      p4k_batch_remove_and_rekey key_epoch manifest_rev members pending_removals
        (Pion.Array.ofList []) pins epoch_keys actor_sub has_promote promote_owner_sub =
        ok (.Ok (plan, final_members, next_keys)) ∧
      plan.rekey_pending = false ∧
      plan.next_epoch.val = key_epoch.val + 1 ∧
      (∃ o ∈ final_members.val, o.role = .Owner) := by
  let extra : Pion.Array Str := Pion.Array.ofList []
  let filt := members.val.filter (fun m => !(pending_removals.val.any (fun s => Rt.eq s m.sub) || extra.val.any (fun s => Rt.eq s m.sub)))
  -- Show any member not in pending_removals is in `filt`
  have hmem_filt : ∀ m, m ∈ filt ↔ m ∈ members.val ∧ m.sub ∉ pending_removals.val := by
    intro m
    simp only [filt, extra, Pion.Array.ofList, List.mem_filter, List.any_nil, Bool.or_false,
      Bool.not_eq_true', List.any_eq_false, rt_eq_true_iff]
    constructor
    · rintro ⟨hm, hnp⟩; exact ⟨hm, fun h => hnp m.sub h rfl⟩
    · rintro ⟨hm, hnp⟩; exact ⟨hm, fun s hs he => hnp (he ▸ hs)⟩
  -- Pick the tiered succession witness `(actor, has_promote, promo_sub)`!
  -- Tier 1: surviving Owner -> acts without promotion
  -- Tier 2: no surviving Owner, surviving Admin -> Admin acts & promotes self to Owner
  -- Tier 3: no surviving Owner & no surviving Admin -> surviving Member acts & promotes self to Owner
  have hwitness : ∃ (actor : KernelMember) (has_promote : Bool) (promo_sub : Str),
      actor ∈ filt ∧
      ((∃ o ∈ filt, o.role = .Owner) → actor.role = .Owner ∧ has_promote = false) ∧
      ((¬ ∃ o ∈ filt, o.role = .Owner) → (∃ a ∈ filt, a.role = .Admin) →
        actor.role = .Admin ∧ has_promote = true ∧ promo_sub = actor.sub) ∧
      ((¬ ∃ o ∈ filt, o.role = .Owner) → (¬ ∃ a ∈ filt, a.role = .Admin) →
        has_promote = true ∧ promo_sub = actor.sub) := by
    by_cases ho : ∃ o ∈ filt, o.role = .Owner
    · obtain ⟨o, hof, hor⟩ := ho
      exact ⟨o, false, Str.lit "", hof, fun _ => ⟨hor, rfl⟩,
        fun hno _ => absurd ⟨o, hof, hor⟩ hno, fun hno _ => absurd ⟨o, hof, hor⟩ hno⟩
    · by_cases ha : ∃ a ∈ filt, a.role = .Admin
      · obtain ⟨a, haf, har⟩ := ha
        exact ⟨a, true, a.sub, haf, fun h => absurd h ho,
          fun _ _ => ⟨har, rfl, rfl⟩, fun _ hna => absurd ⟨a, haf, har⟩ hna⟩
      · obtain ⟨s, hsm, hsnp⟩ := hsurvivor
        have hsf : s ∈ filt := (hmem_filt s).2 ⟨hsm, hsnp⟩
        exact ⟨s, true, s.sub, hsf, fun h => absurd h ho,
          fun _ h => absurd h ha, fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨actor, has_promote, promo_sub, hact_filt, htier1, htier2, htier3⟩ := hwitness
  -- Now evaluate `p4k_batch_remove_and_rekey` step-by-step on this exact witness!
  have hke_ne : (key_epoch == 18446744073709551615#u64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq; rw [heq] at hke_lt; simp at hke_lt
  have hmr_ne : (manifest_rev == 18446744073709551615#u64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq; rw [heq] at hmr_lt; simp at hmr_lt
  have hpin_ok := all_members_strictly_pinned_complete pins members hp_len hm_len hup hall_pinned
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq members hm_len
  have h0v : (0#i32 : I32).val = 0 := by simp
  have hinit0 : BatchLoop0Inv members.val pending_removals.val extra.val actor.sub
      (members.val.take (0#i32 : I32).val.toNat) (Pion.Array.ofList [] : Pion.Array KernelMember).val
      false false 0#i32 0#i32 false .Member := by
    simp [BatchLoop0Inv, Pion.Array.ofList]
  obtain ⟨surv, rem, exo, so, sa, af, ar, hl0, hinv0⟩ :=
    batch_rekey_loop0_spec n members pending_removals extra actor.sub hn hm_len hpr_len (by simp [extra, Pion.Array.ofList])
      members.val.length (Pion.Array.ofList []) false false 0#i32 0#i32 false .Member 0#i32
      (by omega) (by omega) (by omega) hinit0
  have hsurv_eq : surv.val = filt := hinv0.1
  have hrem_true : rem = true := hinv0.2.1.2 (by obtain ⟨r, hrm, hrp⟩ := hdeparted; exact ⟨r, hrm, .inl hrp⟩)
  have hsurv_len : surv.val.length ≤ 2147483647 := by
    rw [hsurv_eq]; exact (List.length_filter_le _ _).trans hm_len
  have hsurv_ne0 : surv.val.length ≠ 0 := by
    intro h0; rw [hsurv_eq] at h0; rw [List.eq_nil_of_length_eq_zero h0] at hact_filt; cases hact_filt
  obtain ⟨sl, hsl, hsl_eq⟩ := arr_len_eq surv hsurv_len
  have hsl_ne0 : (sl == 0#i32) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq; rw [heq] at hsl; simp at hsl; exact hsurv_ne0 (by omega)
  have haf_true : af = true := hinv0.2.2.2.2.2.1.2 ⟨actor, hsurv_eq ▸ hact_filt, rfl⟩
  -- Since `UniqueMemberSubs members.val`, `ar = actor.role`
  have har_eq : ar = actor.role := by
    obtain ⟨m, hm_surv, hm_sub, hm_role⟩ := hinv0.2.2.2.2.2.2 haf_true
    rw [hsurv_eq] at hm_surv
    have hm_mem : m ∈ members.val := ((hmem_filt m).1 hm_surv).1
    have ha_mem : actor ∈ members.val := ((hmem_filt actor).1 hact_filt).1
    obtain ⟨jm, hjm, rfl⟩ := List.mem_iff_getElem.1 hm_mem
    obtain ⟨ja, hja, rfl⟩ := List.mem_iff_getElem.1 ha_mem
    have hidx := unique_member_eq hu hjm hja hm_sub
    subst hidx; exact hm_role.symm
  have hextra_len : extra.length = ok 0#i32 := by
    obtain ⟨z, hz, hzeq⟩ := arr_len_eq extra (by simp [extra, Pion.Array.ofList])
    have hz0 : z = 0#i32 := i32_ext (by simp [extra, Pion.Array.ofList] at hz; simp; omega)
    subst hz0; exact hzeq
  have hextra_gt_f : decide ((0#i32 : I32) > 0#i32) = false := by
    apply decide_eq_false; intro h; have : (0#i32 : I32).val < (0#i32 : I32).val := h; omega
  -- Verify tier_err is false!
  have htier_false : (if decide (so > 0#i32) then
      Rt.eq ar .Member || has_promote
    else
      (decide (sa > 0#i32) && Rt.eq ar .Member) || !has_promote) = false := by
    by_cases hso_pos : so.val > 0
    · have hso_dec : decide (so > 0#i32) = true := by
        have : so > 0#i32 := by show (0#i32 : I32).val < so.val; simp; omega
        simp [this]
      rw [ite_eq_left hso_dec]
      have hcnt_pos : 0 < surv.val.countP (fun m => Rt.eq m.role .Owner) := by
        have := hinv0.2.2.2.1; omega
      obtain ⟨o, ho_s, hor⟩ := List.countP_pos_iff.1 hcnt_pos
      have ⟨har_ow, hhp_f⟩ := htier1 ⟨o, hsurv_eq ▸ ho_s, (rt_eq_true_iff _ _).1 hor⟩
      rw [har_eq, har_ow, hhp_f]
      have hne_m : Rt.eq Pt.droppass_profile4.MemberRole.Owner .Member = false := (rt_eq_false_iff _ _).2 (by intro h; cases h)
      simp [hne_m]
    · have hso_dec : decide (so > 0#i32) = false := by
        have : ¬ (so > 0#i32) := by intro h; have : (0#i32 : I32).val < so.val := h; simp at this; omega
        simp [this]
      rw [hso_dec, ite_eq_right Bool.false_ne_true]
      have hno_ow : ¬ ∃ o ∈ filt, o.role = .Owner := by
        rintro ⟨o, hof, hor⟩
        have hpos : 0 < surv.val.countP (fun m => Rt.eq m.role .Owner) :=
          List.countP_pos_iff.2 ⟨o, hsurv_eq ▸ hof, (rt_eq_true_iff _ _).2 hor⟩
        have := hinv0.2.2.2.1; omega
      by_cases hsa_pos : sa.val > 0
      · have hcnt_a : 0 < surv.val.countP (fun m => Rt.eq m.role .Admin) := by
          have := hinv0.2.2.2.2.1; omega
        obtain ⟨a, ha_s, har_a⟩ := List.countP_pos_iff.1 hcnt_a
        have ⟨har_adm, hhp_t, _⟩ := htier2 hno_ow ⟨a, hsurv_eq ▸ ha_s, (rt_eq_true_iff _ _).1 har_a⟩
        rw [har_eq, har_adm, hhp_t]
        have hne_m : Rt.eq Pt.droppass_profile4.MemberRole.Admin .Member = false := (rt_eq_false_iff _ _).2 (by intro h; cases h)
        simp [hne_m]
      · have hsa_dec : decide (sa > 0#i32) = false := by
          have : ¬ (sa > 0#i32) := by intro h; have : (0#i32 : I32).val < sa.val := h; simp at this; omega
          simp [this]
        have hno_adm : ¬ ∃ a ∈ filt, a.role = .Admin := by
          rintro ⟨a, haf, har_a⟩
          have hpos : 0 < surv.val.countP (fun m => Rt.eq m.role .Admin) :=
            List.countP_pos_iff.2 ⟨a, hsurv_eq ▸ haf, (rt_eq_true_iff _ _).2 har_a⟩
          have := hinv0.2.2.2.2.1; omega
        have ⟨hhp_t, _⟩ := htier3 hno_ow hno_adm
        rw [hsa_dec, hhp_t]; rfl
  -- Now run Loop 1, Loop 2, Loop 3
  obtain ⟨sn, hsn, hsn_eq⟩ := arr_len_eq surv hsurv_len
  have hinit1 : BatchLoop1Inv surv.val has_promote promo_sub
      (surv.val.take (0#i32 : I32).val.toNat) (Pion.Array.ofList [] : Pion.Array KernelMember).val false 0#i32 := by
    simp [BatchLoop1Inv, Pion.Array.ofList]
  obtain ⟨fm, pf, fo, hl1, hinv1⟩ :=
    batch_rekey_loop1_spec sn surv has_promote promo_sub hsn hsurv_len
      surv.val.length (Pion.Array.ofList []) false 0#i32 0#i32 (by omega) (by omega) (by omega) hinit1
  -- Show `has_promote && !pf = false` and `fo != 0`
  have hpromo_ok : (has_promote && !pf) = false := by
    cases hhp : has_promote
    · rfl
    · have hps_in : ∃ s ∈ surv.val, s.sub = promo_sub := by
        by_cases ho : ∃ o ∈ filt, o.role = .Owner
        · have := (htier1 ho).2; rw [hhp] at this; cases this
        · by_cases ha : ∃ a ∈ filt, a.role = .Admin
          · have hps := (htier2 ho ha).2.2
            exact ⟨actor, hsurv_eq ▸ hact_filt, hps.symm⟩
          · have hps := (htier3 ho ha).2
            exact ⟨actor, hsurv_eq ▸ hact_filt, hps.symm⟩
      have hpf_t : pf = true := hinv1.2.1.2 ⟨hhp, hps_in⟩
      simp [hpf_t]
  have hhas_fm_owner : ∃ o ∈ fm.val, o.role = .Owner := by
    by_cases ho : ∃ o ∈ filt, o.role = .Owner
    · obtain ⟨o, hof, hor⟩ := ho
      have hhp_f := (htier1 ⟨o, hof, hor⟩).2
      refine ⟨o, ?_, hor⟩
      rw [hinv1.1]
      exact List.mem_map.2 ⟨o, hsurv_eq ▸ hof, by simp [hhp_f]⟩
    · have ⟨hhp_t, hps_eq⟩ : has_promote = true ∧ promo_sub = actor.sub := by
        by_cases ha : ∃ a ∈ filt, a.role = .Admin
        · exact (htier2 ho ha).2
        · exact htier3 ho ha
      let promoted := Pt.droppass_profile4.KernelMember.mk actor.sub .Owner actor.enc_pk_hash actor.sign_pk_hash actor.recovery_sign_pk_hash
      refine ⟨promoted, ?_, rfl⟩
      rw [hinv1.1]
      exact List.mem_map.2 ⟨actor, hsurv_eq ▸ hact_filt, by simp [hhp_t, hps_eq, rt_eq_self, promoted]⟩
  have hfo_ne0 : (fo == 0#i32) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have hcnt_pos : 0 < fm.val.countP (fun m => Rt.eq m.role .Owner) := by
      obtain ⟨o, ho, hor⟩ := hhas_fm_owner
      exact List.countP_pos_iff.2 ⟨o, ho, (rt_eq_true_iff _ _).2 hor⟩
    have h0 : fo.val = 0 := by rw [heq]; simp
    have := hinv1.2.2; omega
  have hfm_len : fm.val.length ≤ 2147483647 := by
    rw [hinv1.1, List.length_map]; exact hsurv_len
  obtain ⟨ekn, hekn, hekn_eq⟩ := arr_len_eq epoch_keys hek_len
  obtain ⟨nk1, hl2, _, _, _⟩ :=
    batch_rekey_loop2_spec ekn epoch_keys key_epoch fm hekn hek_len hfm_len
      epoch_keys.val.length (Pion.Array.ofList []) 0#i32 (by omega) (by omega) (by omega)
  obtain ⟨fnl, hfnl, hfnl_eq⟩ := arr_len_eq fm hfm_len
  have hl3 := batch_rekey_loop3_eq fnl fm (Pion.U64.add key_epoch 1#u64) hfnl hfm_len
    fm.val.length nk1 0#i32 (by omega) (by omega) (by omega)
  refine ⟨actor.sub, has_promote, promo_sub,
    Pt.droppass_profile4.KernelBatchRekeyPlan.mk (Pion.U64.add key_epoch 1#u64) (Pion.U64.add manifest_rev 1#u64) false,
    fm,
    ⟨nk1.val ++ (fm.val.drop (0#i32 : I32).val.toNat).map (fun m => Pt.droppass_profile4.KernelEpochKeyRef.mk m.sub (Pion.U64.add key_epoch 1#u64))⟩,
    ?_, rfl, u64_add_val key_epoch 1#u64 hke_lt, hhas_fm_owner⟩
  unfold p4k_batch_remove_and_rekey
  rw [hke_ne, hmr_ne, Bool.or_self, ite_eq_right Bool.false_ne_true]
  rw [hpin_ok, b_ok, hlen_eq, b_ok, hl0, b_ok8]
  rw [hrem_true, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [hsl_eq, b_ok, hsl_ne0, ite_eq_right Bool.false_ne_true]
  rw [haf_true, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [hextra_len, b_ok]; dsimp only; rw [hextra_gt_f, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  rw [htier_false, ite_eq_right Bool.false_ne_true]
  have hsn_sl : sl = sn := i32_ext (by omega)
  rw [b_ok, hsn_sl, hl1, b_ok4]
  rw [hpromo_ok, ite_eq_right Bool.false_ne_true]
  rw [hfo_ne0, ite_eq_right Bool.false_ne_true]
  rw [hekn_eq, b_ok, hl2, b_ok2]
  rw [hfnl_eq, b_ok, hl3, b_ok2]

-- ============================================================================
-- 5. PLAIN-MEMBER SELF-ROTATION `only_self_keys_changed`
-- ============================================================================

def OnlySelfKeysChanged (prev_members next_members : List KernelMember) (actor_sub : Str) : Prop :=
  next_members.length = prev_members.length ∧
  (∀ pm ∈ prev_members, ∃ nm ∈ next_members,
    nm.sub = pm.sub ∧ nm.role = pm.role ∧
    (pm.sub ≠ actor_sub →
      nm.enc_pk_hash = pm.enc_pk_hash ∧
      nm.sign_pk_hash = pm.sign_pk_hash ∧
      nm.recovery_sign_pk_hash = pm.recovery_sign_pk_hash)) ∧
  (∀ nm ∈ next_members, ∃ pm ∈ prev_members, pm.sub = nm.sub)

theorem self_rotation_loop0_sound
    (pn : I32) (prev_members next_members : Pion.Array KernelMember) (actor_sub : Str)
    (hpn : pn.val = prev_members.val.length)
    (hp_len : prev_members.val.length ≤ 2147483647)
    (hn_len : next_members.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ pn.val → pn.val - i.val = k →
      (p4k_verify_self_rotation_loop0 pn prev_members next_members actor_sub i ≠ ok (.inl (.Ok ()))) ∧
      (∀ res, p4k_verify_self_rotation_loop0 pn prev_members next_members actor_sub i = ok (.inr res) →
        ∀ j, i.val.toNat ≤ j → (hj : j < prev_members.val.length) →
          let pm := prev_members.val[j]'hj
          ∃ nm ∈ next_members.val, nm.sub = pm.sub ∧ nm.role = pm.role ∧
            (pm.sub ≠ actor_sub →
              nm.enc_pk_hash = pm.enc_pk_hash ∧
              nm.sign_pk_hash = pm.sign_pk_hash ∧
              nm.recovery_sign_pk_hash = pm.recovery_sign_pk_hash)) := by
  intro k
  induction k with
  | zero =>
    intro i hi0 hle hk
    have hb : p4k_verify_self_rotation_loop0.body pn prev_members next_members actor_sub i = ok (.done (.inr i)) := by
      unfold p4k_verify_self_rotation_loop0.body
      have hlt : ¬ (i < pn) := by intro h; have : i.val < pn.val := h; omega
      rw [ite_eq_right hlt]
    unfold p4k_verify_self_rotation_loop0
    rw [loop_step_done hb]
    exact ⟨fun hc => (by have := ok_inj hc; cases this), fun _ _ j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro i hi0 hle hk
    have hlt : i < pn := by show i.val < pn.val; omega
    have hi_lt : i.val.toNat < prev_members.val.length := by omega
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
    have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
    have hih := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
    set pm := prev_members.val[i.val.toNat]'hi_lt
    obtain ⟨n_idx, hfind, hspec⟩ := p4k_find_member_index_spec next_members pm.sub hn_len
    by_cases hn_lt : n_idx.val < 0
    · have hlt_dec : decide (n_idx < 0#i32) = true := by
        have : n_idx < 0#i32 := by show n_idx.val < (0#i32 : I32).val; simp; omega
        simp [this]
      have hb : p4k_verify_self_rotation_loop0.body pn prev_members next_members actor_sub i =
          ok (.done (.inl (.Err .Unauthorized))) := by
        unfold p4k_verify_self_rotation_loop0.body
        rw [ite_eq_left hlt, arr_get_eq prev_members i hi0 (by omega), b_ok, hfind, b_ok, ite_eq_left hlt_dec]
      unfold p4k_verify_self_rotation_loop0
      rw [loop_step_done hb]
      exact ⟨fun hc => (by have := ok_inj hc; cases this), fun _ hc => (by have := ok_inj hc; cases this)⟩
    · have hn_ge : 0 ≤ n_idx.val := by omega
      rw [if_pos hn_ge] at hspec
      have hlt_dec : decide (n_idx < 0#i32) = false := by
        have : ¬ (n_idx < 0#i32) := by intro hc; have : n_idx.val < (0#i32 : I32).val := hc; simp at this; omega
        simp [this]
      set nm := next_members.val[n_idx.val.toNat]'(by omega)
      cases hrole : Rt.eq nm.role pm.role
      · have hb : p4k_verify_self_rotation_loop0.body pn prev_members next_members actor_sub i =
            ok (.done (.inl (.Err .Unauthorized))) := by
          unfold p4k_verify_self_rotation_loop0.body
          rw [ite_eq_left hlt, arr_get_eq prev_members i hi0 (by omega), b_ok, hfind, b_ok,
            hlt_dec, ite_eq_right Bool.false_ne_true, arr_get_eq next_members n_idx hn_ge hspec.1, b_ok]
          change (if (!Rt.eq nm.role pm.role) = true then _ else _) = _
          rw [hrole, Bool.not_false, ite_eq_left rfl]
        unfold p4k_verify_self_rotation_loop0
        rw [loop_step_done hb]
        exact ⟨fun hc => (by have := ok_inj hc; cases this), fun _ hc => (by have := ok_inj hc; cases this)⟩
      · have hrole_eq : nm.role = pm.role := (rt_eq_true_iff _ _).1 hrole
        cases hself : Rt.eq pm.sub actor_sub
        · cases hpk : ((!Rt.eq nm.enc_pk_hash pm.enc_pk_hash || !Rt.eq nm.sign_pk_hash pm.sign_pk_hash) ||
              !Rt.eq nm.recovery_sign_pk_hash pm.recovery_sign_pk_hash)
          · have hb : p4k_verify_self_rotation_loop0.body pn prev_members next_members actor_sub i =
                ok (.cont (Pion.I32.add i 1#i32)) := by
              unfold p4k_verify_self_rotation_loop0.body
              rw [ite_eq_left hlt, arr_get_eq prev_members i hi0 (by omega), b_ok, hfind, b_ok,
                hlt_dec, ite_eq_right Bool.false_ne_true, arr_get_eq next_members n_idx hn_ge hspec.1, b_ok]
              change (if (!Rt.eq nm.role pm.role) = true then _
                else if ((!Rt.eq pm.sub actor_sub) && (((!Rt.eq nm.enc_pk_hash pm.enc_pk_hash) || (!Rt.eq nm.sign_pk_hash pm.sign_pk_hash)) || (!Rt.eq nm.recovery_sign_pk_hash pm.recovery_sign_pk_hash))) = true then _
                else _) = _
              rw [hrole, Bool.not_true, ite_eq_right Bool.false_ne_true,
                hself, Bool.not_false, hpk, Bool.true_and, ite_eq_right Bool.false_ne_true]
            unfold p4k_verify_self_rotation_loop0
            rw [loop_step_cont hb]
            refine ⟨hih.1, ?_⟩
            intro res hloop j hj1 hj2
            by_cases hjeq : j = i.val.toNat
            · subst hjeq
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hpk
              exact ⟨nm, List.getElem_mem (by omega), hspec.2 (by omega), hrole_eq, fun _ =>
                ⟨(rt_eq_true_iff _ _).1 hpk.1.1, (rt_eq_true_iff _ _).1 hpk.1.2, (rt_eq_true_iff _ _).1 hpk.2⟩⟩
            · exact hih.2 res hloop j (by omega) hj2
          · have hb : p4k_verify_self_rotation_loop0.body pn prev_members next_members actor_sub i =
                ok (.done (.inl (.Err .Unauthorized))) := by
              unfold p4k_verify_self_rotation_loop0.body
              rw [ite_eq_left hlt, arr_get_eq prev_members i hi0 (by omega), b_ok, hfind, b_ok,
                hlt_dec, ite_eq_right Bool.false_ne_true, arr_get_eq next_members n_idx hn_ge hspec.1, b_ok]
              change (if (!Rt.eq nm.role pm.role) = true then _
                else if ((!Rt.eq pm.sub actor_sub) && (((!Rt.eq nm.enc_pk_hash pm.enc_pk_hash) || (!Rt.eq nm.sign_pk_hash pm.sign_pk_hash)) || (!Rt.eq nm.recovery_sign_pk_hash pm.recovery_sign_pk_hash))) = true then _
                else _) = _
              rw [hrole, Bool.not_true, ite_eq_right Bool.false_ne_true,
                hself, Bool.not_false, hpk, Bool.true_and, ite_eq_left rfl]
            unfold p4k_verify_self_rotation_loop0
            rw [loop_step_done hb]
            exact ⟨fun hc => (by have := ok_inj hc; cases this), fun _ hc => (by have := ok_inj hc; cases this)⟩
        · have hb : p4k_verify_self_rotation_loop0.body pn prev_members next_members actor_sub i =
              ok (.cont (Pion.I32.add i 1#i32)) := by
            unfold p4k_verify_self_rotation_loop0.body
            rw [ite_eq_left hlt, arr_get_eq prev_members i hi0 (by omega), b_ok, hfind, b_ok,
              hlt_dec, ite_eq_right Bool.false_ne_true, arr_get_eq next_members n_idx hn_ge hspec.1, b_ok]
            change (if (!Rt.eq nm.role pm.role) = true then _
              else if ((!Rt.eq pm.sub actor_sub) && _) = true then _ else _) = _
            rw [hrole, Bool.not_true, ite_eq_right Bool.false_ne_true,
              hself, Bool.not_true, Bool.false_and, ite_eq_right Bool.false_ne_true]
          unfold p4k_verify_self_rotation_loop0
          rw [loop_step_cont hb]
          refine ⟨hih.1, ?_⟩
          intro res hloop j hj1 hj2
          by_cases hjeq : j = i.val.toNat
          · subst hjeq
            have hself_eq : pm.sub = actor_sub := (rt_eq_true_iff _ _).1 hself
            exact ⟨nm, List.getElem_mem (by omega), hspec.2 (by omega), hrole_eq, fun hne => absurd hself_eq hne⟩
          · exact hih.2 res hloop j (by omega) hj2

theorem all_subs_in_members_loop0_sound
    (n : I32) (needles haystack : Pion.Array KernelMember)
    (hn : n.val = needles.val.length)
    (hn_len : needles.val.length ≤ 2147483647)
    (hh_len : haystack.val.length ≤ 2147483647) :
    ∀ (k : Nat) (i : I32), 0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      (p4k_all_subs_in_members_loop0 n needles haystack i ≠ ok (.inl true)) ∧
      (∀ res, p4k_all_subs_in_members_loop0 n needles haystack i = ok (.inr res) →
        ∀ q, i.val.toNat ≤ q → (hq : q < needles.val.length) →
          ∃ h ∈ haystack.val, h.sub = (needles.val[q]'hq).sub) := by
  intro k
  induction k with
  | zero =>
    intro i hi0 hle hk
    have hb : p4k_all_subs_in_members_loop0.body n needles haystack i = ok (.done (.inr i)) := by
      unfold p4k_all_subs_in_members_loop0.body
      have hlt : ¬ (i < n) := by intro h; have : i.val < n.val := h; omega
      rw [ite_eq_right hlt]
    unfold p4k_all_subs_in_members_loop0
    rw [loop_step_done hb]
    exact ⟨fun hc => (by have := ok_inj hc; cases this), fun _ _ q hq1 hq2 => by omega⟩
  | succ k ih =>
    intro i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < needles.val.length := by omega
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
    have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
    have hih := ih (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega)
    set nm := needles.val[i.val.toNat]'hi_lt
    obtain ⟨h_idx, hfind, hspec⟩ := p4k_find_member_index_spec haystack nm.sub hh_len
    by_cases hh_lt : h_idx.val < 0
    · have hlt_dec : decide (h_idx < 0#i32) = true := by
        have : h_idx < 0#i32 := by show h_idx.val < (0#i32 : I32).val; simp; omega
        simp [this]
      have hb : p4k_all_subs_in_members_loop0.body n needles haystack i = ok (.done (.inl false)) := by
        unfold p4k_all_subs_in_members_loop0.body
        rw [ite_eq_left hlt, arr_get_eq needles i hi0 (by omega), b_ok, hfind, b_ok, ite_eq_left hlt_dec]
      unfold p4k_all_subs_in_members_loop0
      rw [loop_step_done hb]
      exact ⟨fun hc => (by have := ok_inj hc; cases this), fun _ hc => (by have := ok_inj hc; cases this)⟩
    · have hh_ge : 0 ≤ h_idx.val := by omega
      rw [if_pos hh_ge] at hspec
      have hlt_dec : decide (h_idx < 0#i32) = false := by
        have : ¬ (h_idx < 0#i32) := by intro hc; have : h_idx.val < (0#i32 : I32).val := hc; simp at this; omega
        simp [this]
      have hb : p4k_all_subs_in_members_loop0.body n needles haystack i = ok (.cont (Pion.I32.add i 1#i32)) := by
        unfold p4k_all_subs_in_members_loop0.body
        rw [ite_eq_left hlt, arr_get_eq needles i hi0 (by omega), b_ok, hfind, b_ok,
          hlt_dec, ite_eq_right Bool.false_ne_true]
      unfold p4k_all_subs_in_members_loop0
      rw [loop_step_cont hb]
      refine ⟨hih.1, ?_⟩
      intro res hloop q hq1 hq2
      by_cases hqeq : q = i.val.toNat
      · subst hqeq
        exact ⟨haystack.val[h_idx.val.toNat]'(by omega), List.getElem_mem (by omega), hspec.2 (by omega)⟩
      · exact hih.2 res hloop q (by omega) hq2

theorem all_subs_in_members_sound
    (needles haystack : Pion.Array KernelMember)
    (hn_len : needles.val.length ≤ 2147483647)
    (hh_len : haystack.val.length ≤ 2147483647)
    (ht : p4k_all_subs_in_members needles haystack = ok true) :
    ∀ nm ∈ needles.val, ∃ h ∈ haystack.val, h.sub = nm.sub := by
  unfold p4k_all_subs_in_members at ht
  obtain ⟨n, hn, hn_eq⟩ := arr_len_eq needles hn_len
  rw [hn_eq, b_ok] at ht
  dsimp only at ht
  obtain ⟨s, hl, ht⟩ := bind_eq_ok ht
  have h0v : (0#i32 : I32).val = 0 := by simp
  cases s with
  | inl b =>
    have hbeq : b = true := ok_inj ht
    subst hbeq
    exact absurd hl (all_subs_in_members_loop0_sound n needles haystack hn hn_len hh_len needles.val.length 0#i32 (by omega) (by omega) (by omega)).1
  | inr res =>
    have hspec := (all_subs_in_members_loop0_sound n needles haystack hn hn_len hh_len needles.val.length 0#i32 (by omega) (by omega) (by omega)).2 res hl
    intro nm hnm
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hnm
    exact hspec q (by omega) hq

/-- Plain-member self-rotation security theorem:
    A plain `.Member` self-rotation transition is accepted ONLY if `rotation_proof_valid = true`,
    `rotated_sub = actor_sub`, `next_epoch = prev_epoch + 1`, and `OnlySelfKeysChanged` holds
    (exact same length, exact same member set, every role unchanged, and every other member's
    public keys strictly unchanged). Blocks removing admins, self-promoting, adding strangers,
    or tampering with other members' keys! -/
theorem self_rotation_only_self_keys_changed
    (prev_epoch next_epoch : U64)
    (prev_members next_members : Pion.Array KernelMember)
    (actor_sub rotated_sub : Str) (rotation_proof_valid : Bool)
    (hp_len : prev_members.val.length ≤ 2147483647)
    (hn_len : next_members.val.length ≤ 2147483647)
    (hok : p4k_verify_self_rotation_transition prev_epoch next_epoch prev_members next_members actor_sub rotated_sub rotation_proof_valid = ok (.Ok ())) :
    rotation_proof_valid = true ∧
    rotated_sub = actor_sub ∧
    next_epoch.val = prev_epoch.val + 1 ∧
    OnlySelfKeysChanged prev_members.val next_members.val actor_sub := by
  unfold p4k_verify_self_rotation_transition at hok
  by_cases hauth : ((!rotation_proof_valid) || (!Rt.eq rotated_sub actor_sub)) = true
  · rw [ite_eq_left hauth] at hok; exact (ok_err_ne_ok hok).elim
  rw [ite_eq_right hauth] at hok
  simp only [Bool.or_eq_true, not_or] at hauth
  have hvalid : rotation_proof_valid = true := by
    cases hv : rotation_proof_valid
    · rw [hv] at hauth; exact absurd rfl hauth.1
    · rfl
  have hrot_eq : rotated_sub = actor_sub := by
    cases hr : Rt.eq rotated_sub actor_sub
    · rw [hr] at hauth; exact absurd rfl hauth.2
    · exact (rt_eq_true_iff _ _).1 hr
  by_cases hepoch : ((prev_epoch == 18446744073709551615#u64) || (next_epoch != Pion.U64.add prev_epoch 1#u64)) = true
  · rw [ite_eq_left hepoch] at hok; exact (ok_err_ne_ok hok).elim
  rw [ite_eq_right hepoch] at hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, ne_eq, not_not] at hepoch
  have hpe_lt : prev_epoch.val + 1 < 2 ^ 64 := by
    have hbound : prev_epoch.val < 2 ^ 64 := prev_epoch.bv.isLt
    have hval_ne : prev_epoch.val ≠ 18446744073709551615 := by
      intro heq; apply hepoch.1
      cases prev_epoch; congr; exact BitVec.eq_of_toNat_eq heq
    omega
  have hne_val : next_epoch.val = prev_epoch.val + 1 := by
    rw [hepoch.2]; exact u64_add_val prev_epoch 1#u64 hpe_lt
  obtain ⟨pn, hpn, hpn_eq⟩ := arr_len_eq prev_members hp_len
  obtain ⟨nn, hnn, hnn_eq⟩ := arr_len_eq next_members hn_len
  rw [hpn_eq, b_ok, hnn_eq, b_ok] at hok
  by_cases hlen_ne : (pn != nn) = true
  · rw [ite_eq_left hlen_ne] at hok; exact (ok_err_ne_ok hok).elim
  rw [ite_eq_right hlen_ne] at hok
  have hpn_nn : pn = nn := by
    simp only [bne_iff_ne, ne_eq, not_not] at hlen_ne; exact hlen_ne
  have hlen_eq : next_members.val.length = prev_members.val.length := by
    have : pn.val = nn.val := congrArg (·.val) hpn_nn; omega
  obtain ⟨all_in, hall_eq, hok⟩ := bind_eq_ok hok
  cases all_in with
  | false =>
    rw [Bool.not_false, ite_eq_left rfl] at hok; exact (ok_err_ne_ok hok).elim
  | true =>
    rw [Bool.not_true, ite_eq_right Bool.false_ne_true] at hok
    dsimp only at hok
    have h0v : (0#i32 : I32).val = 0 := by simp
    obtain ⟨s0, hl0, hok⟩ := bind_eq_ok hok
    cases s0 with
    | inl r =>
      cases r with
      | Err _ => exact (ok_err_ne_ok hok).elim
      | Ok u =>
        cases u
        exact absurd hl0 (self_rotation_loop0_sound pn prev_members next_members actor_sub hpn hp_len hn_len prev_members.val.length 0#i32 (by omega) (by omega) (by omega)).1
    | inr r0 =>
      have hspec0 := (self_rotation_loop0_sound pn prev_members next_members actor_sub hpn hp_len hn_len prev_members.val.length 0#i32 (by omega) (by omega) (by omega)).2 r0 hl0
      have hspec1 := all_subs_in_members_sound next_members prev_members hn_len hp_len hall_eq
      refine ⟨hvalid, hrot_eq, hne_val, hlen_eq, ?_, hspec1⟩
      intro pm hpm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hpm
      exact hspec0 j (by omega) hj

end DropPassProofs.Members
