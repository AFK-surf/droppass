import DropPassProofs.Common

/-!
Formal proofs for lossless Profile 4 migration (`migration_p4_kernel.pion` & `migration_p4.pion`):
1. 3-class (`Personal` / `Workspace` / `Shared`) deterministic ID framing is strictly injective:
   zero cross-class collisions and zero concatenation-boundary collisions.
2. Legacy role mapping is order-preserving (monotone) and never escalates privileges.
3. Member subset migration (`p4k_migrate_members`) produces a deduplicated subset of legacy
   members restricted to `selected_subs`, preserves role ordering without privilege escalation,
   enforces single-owner invariant for `Personal` vaults, and guarantees ≥ 1 Owner.
4. Concurrent dual-device migration merge (`p4k_merge_migrated_record`) enforces tombstone
   dominance (zero resurrection) and monotonic version progression.
5. 7-step migration state machine (`p4_advance_migration`) enforces strict step ordering
   and blocks `CutoverHead` unless `verified_items == total_items ∧ mismatches == 0`.
-/
open Aeneas
open Aeneas.Std hiding Str
open Result ControlFlow Pion
open PionLean.Sem
open droppass_profile4

noncomputable section

namespace DropPassProofs.Migration

-- 1. Pure tag function injectivity across the 3 legacy vault classes
def kindTagVal : LegacyVaultKindP4 → I32
  | .Personal => 0#i32
  | .Workspace => 1#i32
  | .Shared => 2#i32

theorem legacy_vault_kind_tag_eq (k : LegacyVaultKindP4) :
    p4k_legacy_vault_kind_tag k = ok (kindTagVal k) := by
  cases k <;> rfl

theorem legacy_vault_kind_tag_injective (k1 k2 : LegacyVaultKindP4)
    (h : kindTagVal k1 = kindTagVal k2) : k1 = k2 := by
  cases k1 <;> cases k2 <;> first | rfl | simp [kindTagVal] at h

-- 2. Closed-form specification of `p4k_push_i32_loop`
theorem push_i32_loop_eq (n : I32) (src : Pion.Array I32)
    (hn : n.val = src.val.length) (hlen : src.val.length ≤ 2147483647) :
    ∀ (k : Nat) (out : Pion.Array I32) (i : I32),
      0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      p4k_push_i32_loop n src out i = ok (⟨out.val ++ src.val.drop i.val.toNat⟩, n) := by
  intro k
  induction k with
  | zero =>
    intro out i hi0 hle hk
    have hieq : i = n := i32_ext (by omega)
    subst hieq
    have hb : p4k_push_i32_loop.body i src out i = ok (.done (out, i)) := by
      unfold p4k_push_i32_loop.body
      have hlt : ¬ (i < i) := by intro h; have : i.val < i.val := h; omega
      rw [if_neg hlt]
    have hdrop : src.val.drop i.val.toNat = [] := List.drop_eq_nil_of_le (by omega)
    unfold p4k_push_i32_loop
    rw [loop_step_done hb]; simp [hdrop]
  | succ k ih =>
    intro out i hi0 hle hk
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < src.val.length := by omega
    have hb : p4k_push_i32_loop.body n src out i =
        ok (.cont (Pion.Array.push out src.val[i.val.toNat], Pion.I32.add i 1#i32)) := by
      unfold p4k_push_i32_loop.body
      rw [if_pos hlt, arr_get_eq src i hi0 (by omega), b_ok]
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
    have hrec := ih (Pion.Array.push out src.val[i.val.toNat]) (Pion.I32.add i 1#i32)
      (by omega) (by omega) (by omega)
    have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
    rw [htoNat] at hrec
    have hdrop_cons : src.val.drop i.val.toNat = src.val[i.val.toNat] :: src.val.drop (i.val.toNat + 1) :=
      List.drop_eq_getElem_cons hi_lt
    unfold p4k_push_i32_loop at hrec ⊢
    rw [loop_step_cont hb, hrec]
    congr 1
    simp only [Pion.Array.push, hdrop_cons, List.append_assoc, List.singleton_append]

-- Helper lemma: length-prefixed list encoding is injective!
theorem len_prefix_inj {α : Type} {a1 a2 b1 b2 : List α} {n1 n2 : α}
    (hlen : n1 = n2 → a1.length = a2.length)
    (heq : n1 :: (a1 ++ b1) = n2 :: (a2 ++ b2)) :
    n1 = n2 ∧ a1 = a2 ∧ b1 = b2 := by
  injection heq with hn htail
  have hal : a1.length = a2.length := hlen hn
  have ⟨ha, hb⟩ := List.append_inj htail hal
  exact ⟨hn, ha, hb⟩

-- 3. Closed-form representation & strict injectivity of `p4k_encode_tagged_id_preimage`
theorem encode_tagged_id_preimage_eq (kind : LegacyVaultKindP4) (ws vault item : Pion.Array I32)
    (hw : ws.val.length ≤ 2147483647) (hv : vault.val.length ≤ 2147483647)
    (hi : item.val.length ≤ 2147483647) :
    ∃ (wn vn itn : I32),
      wn.val = ws.val.length ∧ vn.val = vault.val.length ∧ itn.val = item.val.length ∧
      p4k_encode_tagged_id_preimage kind ws vault item =
        ok ⟨kindTagVal kind :: wn :: (ws.val ++ vn :: (vault.val ++ itn :: item.val))⟩ := by
  obtain ⟨wn, hwn, hwn_eq⟩ := arr_len_eq ws hw
  obtain ⟨vn, hvn, hvn_eq⟩ := arr_len_eq vault hv
  obtain ⟨itn, hitn, hitn_eq⟩ := arr_len_eq item hi
  refine ⟨wn, vn, itn, hwn, hvn, hitn, ?_⟩
  unfold p4k_encode_tagged_id_preimage
  rw [legacy_vault_kind_tag_eq, b_ok, hwn_eq, b_ok]
  have h0v : (0#i32 : I32).val = 0 := by simp
  have hlw := push_i32_loop_eq wn ws hwn hw ws.val.length
    (Pion.Array.push (Pion.Array.push (Pion.Array.ofList []) (kindTagVal kind)) wn) 0#i32
    (by omega) (by omega) (by omega)
  dsimp only
  rw [hlw, b_ok2, hvn_eq, b_ok]
  have hlv := push_i32_loop_eq vn vault hvn hv vault.val.length
    (Pion.Array.push ⟨(Pion.Array.push (Pion.Array.push (Pion.Array.ofList []) (kindTagVal kind)) wn).val ++ ws.val.drop (0#i32 : I32).val.toNat⟩ vn) 0#i32
    (by omega) (by omega) (by omega)
  rw [hlv, b_ok2, hitn_eq, b_ok]
  have hli := push_i32_loop_eq itn item hitn hi item.val.length
    (Pion.Array.push ⟨(Pion.Array.push ⟨(Pion.Array.push (Pion.Array.push (Pion.Array.ofList []) (kindTagVal kind)) wn).val ++ ws.val.drop (0#i32 : I32).val.toNat⟩ vn).val ++ vault.val.drop (0#i32 : I32).val.toNat⟩ itn) 0#i32
    (by omega) (by omega) (by omega)
  rw [hli, b_ok2]
  congr 1
  have h0drop : (0#i32 : I32).val.toNat = 0 := by simp
  simp only [Pion.Array.push, Pion.Array.ofList, h0drop, List.drop_zero,
    List.nil_append, List.append_assoc, List.cons_append]

theorem encode_tagged_id_preimage_injective
    (k1 k2 : LegacyVaultKindP4) (ws1 ws2 v1 v2 i1 i2 : Pion.Array I32) (out : Pion.Array I32)
    (hw1 : ws1.val.length ≤ 2147483647) (hv1 : v1.val.length ≤ 2147483647) (hi1 : i1.val.length ≤ 2147483647)
    (hw2 : ws2.val.length ≤ 2147483647) (hv2 : v2.val.length ≤ 2147483647) (hi2 : i2.val.length ≤ 2147483647)
    (h1 : p4k_encode_tagged_id_preimage k1 ws1 v1 i1 = ok out)
    (h2 : p4k_encode_tagged_id_preimage k2 ws2 v2 i2 = ok out) :
    k1 = k2 ∧ ws1 = ws2 ∧ v1 = v2 ∧ i1 = i2 := by
  obtain ⟨wn1, vn1, itn1, hwn1, hvn1, hitn1, heq1⟩ := encode_tagged_id_preimage_eq k1 ws1 v1 i1 hw1 hv1 hi1
  obtain ⟨wn2, vn2, itn2, hwn2, hvn2, hitn2, heq2⟩ := encode_tagged_id_preimage_eq k2 ws2 v2 i2 hw2 hv2 hi2
  rw [heq1] at h1; rw [heq2] at h2
  have hlist : kindTagVal k1 :: wn1 :: (ws1.val ++ vn1 :: (v1.val ++ itn1 :: i1.val)) =
      kindTagVal k2 :: wn2 :: (ws2.val ++ vn2 :: (v2.val ++ itn2 :: i2.val)) := by
    have harr := ok_inj (h1.trans h2.symm)
    exact congrArg Pion.Array.val harr
  injection hlist with htag hrest1
  have hk : k1 = k2 := legacy_vault_kind_tag_injective k1 k2 htag
  obtain ⟨_, hws_eq, hrest2⟩ := len_prefix_inj (fun h => by rw [h] at hwn1; omega) hrest1
  obtain ⟨_, hv_eq, hrest3⟩ := len_prefix_inj (fun h => by rw [h] at hvn1; omega) hrest2
  injection hrest3 with _ hi_eq
  refine ⟨hk, ?_, ?_, ?_⟩
  · cases ws1; cases ws2; congr
  · cases v1; cases v2; congr
  · cases i1; cases i2; congr

-- 4. Role mapping order-preservation & no privilege escalation
def legacyRoleRankVal : LegacyRoleP4 → Int
  | .LegacyViewer => 0
  | .LegacyEditor => 1
  | .LegacyAdmin => 2
  | .LegacyOwner => 3

def memberRoleRankVal : MemberRole → Int
  | .Member => 0
  | .Admin => 1
  | .Owner => 2

def mapLegacyRoleVal : LegacyRoleP4 → MemberRole
  | .LegacyOwner => .Owner
  | .LegacyAdmin => .Admin
  | .LegacyEditor => .Member
  | .LegacyViewer => .Member

theorem legacy_role_map_monotone (r1 r2 : LegacyRoleP4)
    (hle : legacyRoleRankVal r1 ≤ legacyRoleRankVal r2) :
    memberRoleRankVal (mapLegacyRoleVal r1) ≤ memberRoleRankVal (mapLegacyRoleVal r2) := by
  cases r1 <;> cases r2 <;> simp [legacyRoleRankVal, memberRoleRankVal, mapLegacyRoleVal] at hle ⊢

theorem legacy_role_map_no_escalation (r : LegacyRoleP4) :
    (r ≠ .LegacyOwner → mapLegacyRoleVal r ≠ .Owner) ∧
    ((r = .LegacyEditor ∨ r = .LegacyViewer) → mapLegacyRoleVal r = .Member) := by
  cases r <;> simp [mapLegacyRoleVal]

-- 5. Member subset migration (`p4k_migrate_members`) invariant proof
def MigratedSubsetInv (legacy : List LegacyMemberP4) (selected : List Str) (out : List MigratedMemberP4) (has_owner : Bool) : Prop :=
  (∀ m' ∈ out, ∃ m ∈ legacy, m'.sub = m.sub ∧ m'.role = mapLegacyRoleVal m.legacy_role ∧ m.sub ∈ selected) ∧
  (has_owner = true → ∃ m' ∈ out, m'.role = .Owner) ∧
  out.Pairwise (fun a b => a.sub ≠ b.sub)

theorem migrate_members_loop_inv (n : I32) (legacy_members : Pion.Array LegacyMemberP4) (selected_subs : Pion.Array Str)
    (hn : n.val = legacy_members.val.length)
    (hlen : legacy_members.val.length ≤ 2147483647)
    (hslen : selected_subs.val.length ≤ 2147483647) :
    ∀ (k : Nat) (out : Pion.Array MigratedMemberP4) (has_owner : Bool) (i : I32),
      0 ≤ i.val → i.val ≤ n.val → n.val - i.val = k →
      out.val.length ≤ i.val.toNat →
      MigratedSubsetInv legacy_members.val selected_subs.val out.val has_owner →
      ∃ (out' : Pion.Array MigratedMemberP4) (ho' : Bool),
        p4k_migrate_members_loop0 n legacy_members selected_subs out has_owner i = ok (out', ho', n) ∧
        out'.val.length ≤ legacy_members.val.length ∧
        MigratedSubsetInv legacy_members.val selected_subs.val out'.val ho' := by
  intro k
  induction k with
  | zero =>
    intro out has_owner i hi0 hle hk hout_len hinv
    have hieq : i = n := i32_ext (by omega)
    subst hieq
    have hb : p4k_migrate_members_loop0.body i legacy_members selected_subs out has_owner i =
        ok (.done (out, has_owner, i)) := by
      unfold p4k_migrate_members_loop0.body
      have hlt : ¬ (i < i) := by intro h; have : i.val < i.val := h; omega
      rw [if_neg hlt]
    unfold p4k_migrate_members_loop0
    rw [loop_step_done hb]
    exact ⟨out, has_owner, rfl, by omega, hinv⟩
  | succ k ih =>
    intro out has_owner i hi0 hle hk hout_len hinv
    have hlt : i < n := by show i.val < n.val; omega
    have hi_lt : i.val.toNat < legacy_members.val.length := by omega
    set m := legacy_members.val[i.val.toNat]
    have hm_mem : m ∈ legacy_members.val := List.getElem_mem hi_lt
    have h1v : (1#i32 : I32).val = 1 := by simp
    have hi1 : (Pion.I32.add i 1#i32).val = i.val + 1 := i32_add_val i 1#i32 (by omega) (by omega)
    have htoNat : (Pion.I32.add i 1#i32).val.toNat = i.val.toNat + 1 := by omega
    cases hsel : selected_subs.val.any (fun s => Rt.eq s m.sub)
    · have hb : p4k_migrate_members_loop0.body n legacy_members selected_subs out has_owner i =
          ok (.cont (out, has_owner, Pion.I32.add i 1#i32)) := by
        unfold p4k_migrate_members_loop0.body
        rw [if_pos hlt, arr_get_eq legacy_members i hi0 (by omega), b_ok,
          p4k_str_in_list_eq selected_subs m.sub hslen, b_ok, hsel]
        simp
      obtain ⟨out', ho', hrec, hlen', hinv'⟩ :=
        ih out has_owner (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega) (by omega) hinv
      unfold p4k_migrate_members_loop0 at hrec ⊢
      rw [loop_step_cont hb, hrec]
      exact ⟨out', ho', rfl, hlen', hinv'⟩
    · have hm_sel : m.sub ∈ selected_subs.val := by
        obtain ⟨s, hs, heq⟩ := List.any_eq_true.1 hsel
        rw [rt_eq_true_iff] at heq; subst heq; exact hs
      cases hex : out.val.any (fun x => Rt.eq x.sub m.sub)
      · have hmap : p4k_map_legacy_role m.legacy_role = ok (mapLegacyRoleVal m.legacy_role) := by
          cases m.legacy_role <;> rfl
        have hnot_in : ∀ x ∈ out.val, x.sub ≠ m.sub := by
          intro x hx heq
          have ht : out.val.any (fun y => Rt.eq y.sub m.sub) = true :=
            List.any_eq_true.2 ⟨x, hx, (rt_eq_true_iff _ _).2 heq⟩
          rw [ht] at hex; cases hex
        let new_m := Pt.droppass_profile4.MigratedMemberP4.mk m.sub (mapLegacyRoleVal m.legacy_role)
        let out1 := Pion.Array.push out new_m
        let ho1 := if Rt.eq (mapLegacyRoleVal m.legacy_role) .Owner then true else has_owner
        have hb : p4k_migrate_members_loop0.body n legacy_members selected_subs out has_owner i =
            ok (.cont (out1, ho1, Pion.I32.add i 1#i32)) := by
          unfold p4k_migrate_members_loop0.body
          rw [if_pos hlt, arr_get_eq legacy_members i hi0 (by omega), b_ok,
            p4k_str_in_list_eq selected_subs m.sub hslen, b_ok, hsel]
          simp only [↓reduceIte]
          rw [p4k_migrated_member_exists_eq out m.sub (by omega), b_ok, hex]
          simp only [Bool.not_false, ↓reduceIte, b_ok]
          rw [hmap, b_ok]
          simp only [b_ok]
          rfl
        have hinv1 : MigratedSubsetInv legacy_members.val selected_subs.val out1.val ho1 := by
          obtain ⟨hsub, hho, hpw⟩ := hinv
          refine ⟨?_, ?_, ?_⟩
          · intro m' hm'
            simp only [out1, Pion.Array.push, List.mem_append, List.mem_singleton] at hm'
            rcases hm' with hm' | rfl
            · exact hsub m' hm'
            · exact ⟨m, hm_mem, rfl, rfl, hm_sel⟩
          · intro htrue
            dsimp only [ho1] at htrue
            split at htrue
            · next hmo =>
              refine ⟨new_m, ?_, (rt_eq_true_iff _ _).1 hmo⟩
              simp [out1, Pion.Array.push]
            · obtain ⟨m', hm', hmr⟩ := hho htrue
              exact ⟨m', by simp [out1, Pion.Array.push, hm'], hmr⟩
          · simp only [out1, Pion.Array.push]
            rw [List.pairwise_append]
            refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb; subst hb
            exact hnot_in a ha
        have hout1_len : out1.val.length ≤ (Pion.I32.add i 1#i32).val.toNat := by
          have hl : out1.val.length = out.val.length + 1 := by simp [out1, Pion.Array.push]
          omega
        obtain ⟨out', ho', hrec, hlen', hinv'⟩ :=
          ih out1 ho1 (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega) hout1_len hinv1
        unfold p4k_migrate_members_loop0 at hrec ⊢
        rw [loop_step_cont hb, hrec]
        exact ⟨out', ho', rfl, hlen', hinv'⟩
      · have hb : p4k_migrate_members_loop0.body n legacy_members selected_subs out has_owner i =
            ok (.cont (out, has_owner, Pion.I32.add i 1#i32)) := by
          unfold p4k_migrate_members_loop0.body
          rw [if_pos hlt, arr_get_eq legacy_members i hi0 (by omega), b_ok,
            p4k_str_in_list_eq selected_subs m.sub hslen, b_ok, hsel]
          simp only [↓reduceIte]
          rw [p4k_migrated_member_exists_eq out m.sub (by omega), b_ok, hex]
          simp
        obtain ⟨out', ho', hrec, hlen', hinv'⟩ :=
          ih out has_owner (Pion.I32.add i 1#i32) (by omega) (by omega) (by omega) (by omega) hinv
        unfold p4k_migrate_members_loop0 at hrec ⊢
        rw [loop_step_cont hb, hrec]
        exact ⟨out', ho', rfl, hlen', hinv'⟩

theorem migrate_members_tail_sound
    (n : I32) (legacy_members : Pion.Array LegacyMemberP4)
    (selected_subs : Pion.Array Str) (out : Pion.Array MigratedMemberP4)
    (hn : n.val = legacy_members.val.length)
    (hlen : legacy_members.val.length ≤ 2147483647)
    (hslen : selected_subs.val.length ≤ 2147483647)
    (hok : p4k_migrate_members_tail n legacy_members selected_subs = ok (.Ok out)) :
    (∀ m' ∈ out.val, ∃ m ∈ legacy_members.val,
      m'.sub = m.sub ∧ m'.role = mapLegacyRoleVal m.legacy_role ∧ m.sub ∈ selected_subs.val) ∧
    (∃ o ∈ out.val, o.role = .Owner) ∧
    out.val.Pairwise (fun a b => a.sub ≠ b.sub) := by
  unfold p4k_migrate_members_tail at hok
  have h0v : (0#i32 : I32).val = 0 := by simp
  have hinit : MigratedSubsetInv legacy_members.val selected_subs.val [] false :=
    ⟨fun _ h => (by cases h), fun h => (by cases h), List.Pairwise.nil⟩
  obtain ⟨out', ho', hloop, hlen', hinv'⟩ :=
    migrate_members_loop_inv n legacy_members selected_subs hn hlen hslen legacy_members.val.length
      (Pion.Array.ofList []) false 0#i32 (by omega) (by omega) (by omega) (by simp) hinit
  dsimp only at hok
  rw [hloop, b_ok3] at hok
  cases ho'
  · rw [Bool.not_false, ite_eq_left rfl, b_ok, ite_eq_left rfl] at hok
    exact (ok_err_ne_ok hok).elim
  · rw [Bool.not_true, ite_eq_right (by decide)] at hok
    obtain ⟨on_, _, hon_eq⟩ := arr_len_eq out' (by omega)
    rw [hon_eq, b_ok, b_ok] at hok
    split at hok
    · exact (ok_err_ne_ok hok).elim
    · have hEq := ok_ok_inj hok; subst hEq
      exact ⟨hinv'.1, hinv'.2.1 rfl, hinv'.2.2⟩

theorem migrate_members_subset_no_escalation_and_has_owner
    (kind : LegacyVaultKindP4) (legacy_members : Pion.Array LegacyMemberP4)
    (selected_subs : Pion.Array Str) (out : Pion.Array MigratedMemberP4)
    (hlen : legacy_members.val.length ≤ 2147483647)
    (hslen : selected_subs.val.length ≤ 2147483647)
    (hok : p4k_migrate_members kind legacy_members selected_subs = ok (.Ok out)) :
    (∀ m' ∈ out.val, ∃ m ∈ legacy_members.val,
      m'.sub = m.sub ∧ m'.role = mapLegacyRoleVal m.legacy_role ∧ m.sub ∈ selected_subs.val) ∧
    (∃ o ∈ out.val, o.role = .Owner) ∧
    out.val.Pairwise (fun a b => a.sub ≠ b.sub) ∧
    (kind = .Personal → legacy_members.val.length = 1 ∧
      ∀ m ∈ legacy_members.val, m.legacy_role = .LegacyOwner) := by
  unfold p4k_migrate_members at hok
  obtain ⟨n, hn, hlen_eq⟩ := arr_len_eq legacy_members hlen
  rw [hlen_eq, b_ok] at hok
  by_cases hkind : kind = .Personal
  · subst hkind
    rw [ite_eq_left (rt_eq_self _)] at hok
    by_cases hn1 : n != 1#i32
    · rw [ite_eq_left hn1] at hok; exact (ok_err_ne_ok hok).elim
    · rw [ite_eq_right hn1] at hok
      have hn1_eq : n.val = 1 := by
        simp only [bne_iff_ne, ne_eq, not_not] at hn1
        rw [hn1]; simp
      have hlen1 : legacy_members.val.length = 1 := by omega
      have h0v : (0#i32 : I32).val = 0 := by simp
      rw [arr_get_eq legacy_members 0#i32 (by omega) (by omega), b_ok] at hok
      split at hok
      · exact (ok_err_ne_ok hok).elim
      · next hro_not_f =>
        have hro : (legacy_members.val[0]'(by omega)).legacy_role = .LegacyOwner := by
          cases h : Rt.eq (legacy_members.val[0]'(by omega)).legacy_role .LegacyOwner
          · simp [h] at hro_not_f
          · exact (rt_eq_true_iff _ _).1 h
        obtain ⟨h1, h2, h3⟩ := migrate_members_tail_sound n legacy_members selected_subs out hn hlen hslen hok
        refine ⟨h1, h2, h3, fun _ => ⟨hlen1, ?_⟩⟩
        intro m hm
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm
        have hidx0 : idx = 0 := by omega
        subst hidx0; exact hro
  · have hkf : Rt.eq kind .Personal = false := (rt_eq_false_iff _ _).2 hkind
    rw [ite_eq_right (by simp [hkf])] at hok
    obtain ⟨h1, h2, h3⟩ := migrate_members_tail_sound n legacy_members selected_subs out hn hlen hslen hok
    exact ⟨h1, h2, h3, fun hk => absurd hk hkind⟩

-- 6. Concurrent migration merge: tombstone dominance (zero resurrection) & version monotonicity
theorem merge_migrated_record_no_resurrection
    (cur incoming res : MigratedRecordState) (id_ok : Bool)
    (hok : p4k_merge_migrated_record true cur incoming id_ok = ok (.Ok res)) :
    res.ver.val ≥ cur.ver.val ∧ res.ver.val ≥ incoming.ver.val ∧
    (cur.is_tombstone = true → cur.ver.val ≥ incoming.ver.val → res = cur ∧ res.is_tombstone = true) ∧
    (incoming.is_tombstone = true → incoming.ver.val ≥ cur.ver.val →
      res.is_tombstone = true ∧ res.ver = incoming.ver) := by
  unfold p4k_merge_migrated_record at hok
  split at hok; · exact (ok_err_ne_ok hok).elim
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  split at hok; · exact (ok_err_ne_ok hok).elim
  split at hok
  · next hct =>
    have hEq := ok_ok_inj hok; subst hEq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    have hge : incoming.ver.val ≤ cur.ver.val := hct.2
    refine ⟨le_refl _, hge, fun _ _ => ⟨rfl, hct.1⟩, ?_⟩
    intro _ hige
    exact ⟨hct.1, u64_ext (by omega)⟩
  · next hnct =>
    split at hok
    · next hit =>
      have hEq := ok_ok_inj hok; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
      have hge : cur.ver.val ≤ incoming.ver.val := hit.2
      refine ⟨hge, le_refl _, ?_, fun _ _ => ⟨hit.1, rfl⟩⟩
      intro hct hcg
      exfalso; apply hnct
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hct, hcg⟩
    · next hnit =>
      have hinner := ok_inj hok
      split at hinner
      · next hgt =>
        injection hinner with hEq; subst hEq
        have hgt' : cur.ver.val < incoming.ver.val := of_decide_eq_true hgt
        refine ⟨by omega, le_refl _, ?_, ?_⟩
        · intro _ hcg; omega
        · intro hit _; exfalso; apply hnit
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hit, by omega⟩
      · next hngt =>
        injection hinner with hEq; subst hEq
        have hle' : incoming.ver.val ≤ cur.ver.val := by
          by_contra hc; apply hngt
          exact decide_eq_true (by show cur.ver.val < incoming.ver.val; omega)
        refine ⟨le_refl _, hle', ?_, ?_⟩
        · intro hct hcg; exfalso; apply hnct
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hct, hcg⟩
        · intro hit hige; exfalso; apply hnit
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hit, hige⟩

-- 7. 7-step migration state machine: strict step ordering & CutoverHead parity gate
def stepIndexVal : MigrationStepP4 → Int
  | .NotStarted => 0
  | .ShadowSnapshot => 1
  | .DeterministicIdMap => 2
  | .DualWriteShadow => 3
  | .ParityVerify => 4
  | .CutoverHead => 5
  | .Completed => 6

theorem advance_migration_strict_order_and_parity_gate
    (state next : MigrationStateP4) (target : MigrationStepP4)
    (hok : p4_advance_migration state target = ok (.Ok next)) :
    next.step = target ∧
    stepIndexVal next.step = stepIndexVal state.step + 1 ∧
    (target = .DualWriteShadow → state.mapped_items = state.total_items) ∧
    (target = .CutoverHead → state.step = .ParityVerify ∧ state.verified_items = state.total_items ∧ state.mismatches = 0#i32) := by
  unfold p4_advance_migration at hok
  cases hst : state.step <;> cases target <;> rw [hst] at hok <;> dsimp only at hok
  all_goals first
    | exact (ok_err_ne_ok hok).elim
    | (have hEq := ok_ok_inj hok; subst hEq;
       exact ⟨rfl, rfl, fun h => (by cases h), fun h => (by cases h)⟩)
    | (split at hok
       · exact (ok_err_ne_ok hok).elim
       · next hcond =>
         have hEq := ok_ok_inj hok; subst hEq
         refine ⟨rfl, rfl, ?_, ?_⟩
         · first
           | (intro h; cases h; done)
           | (intro _; simp only [bne_iff_ne, ne_eq, not_not] at hcond; exact hcond)
         · first
           | (intro h; cases h; done)
           | (intro _; simp only [Bool.or_eq_true, bne_iff_ne, not_or, ne_eq, not_not] at hcond;
              exact ⟨rfl, hcond.1, hcond.2⟩))

end DropPassProofs.Migration
