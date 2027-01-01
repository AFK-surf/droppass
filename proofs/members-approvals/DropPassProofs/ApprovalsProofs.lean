import DropPassProofs.Common

/-!
Formal security proofs for DropPass Profile 4 Q2 (plugin standing grants) &
Q3 (dual-end single-commit-point approval state machine):
1. Single commit point & irreversibility: once in `Approved`/`Denied`/`Expired`/`Cancelled`,
   every subsequent decision returns `Err(.AlreadyDecided)` and state is unchanged;
   concurrent dual-end approve/deny has strictly at most one winner (a denied request
   can NEVER flip to approved).
2. Hard TTL bounds (`1 ≤ ttl_secs ≤ 86400`) & server-clock expiry adjudication:
   out-of-range TTL is always rejected; expired requests can NEVER be approved.
3. Memory-only ephemeral key & dual-signature binding: `req_eph_pk_hash == caller_disk_pk_hash`,
   `req_eph_pk_hash == ""`, `!eph_is_memory_only`, `!caller_registered`, or invalid
   caller/approver signatures are ALWAYS rejected.
4. Revocation completeness: any revoked `caller_id` or revoked `plugin_grant_id`
   is ALWAYS rejected on both submission and approval.
-/
open Aeneas
open Aeneas.Std hiding Str
open Result Pion
open PionLean.Sem
open droppass_profile4

noncomputable section

namespace DropPassProofs.Approvals

-- 1. TTL hard bounds characterization
theorem approval_ttl_valid_iff (ttl : U64) :
    p4k_approval_ttl_valid ttl = ok (decide (1 ≤ ttl.val ∧ ttl.val ≤ 86400)) := by
  unfold p4k_approval_ttl_valid P4K_APPROVAL_MAX_TTL_SECS
  have h1 : (1#u64 : U64).val = 1 := by simp
  have hmax : (86400#u64 : U64).val = 86400 := by simp
  by_cases hge : ttl >= 1#u64
  · rw [ite_eq_left (decide_eq_true hge), b_ok]
    congr 1
    have hge' : 1 ≤ ttl.val := by
      have : (1#u64 : U64).val ≤ ttl.val := hge; omega
    by_cases hle : ttl <= 86400#u64
    · have hle' : ttl.val ≤ 86400 := by
        have : ttl.val ≤ (86400#u64 : U64).val := hle; omega
      simp [hle, hge', hle']
    · have hle' : ¬ ttl.val ≤ 86400 := by
        intro hc; apply hle; show ttl.val ≤ (86400#u64 : U64).val; omega
      simp [hle, hle']
  · rw [ite_eq_right (by simp [hge])]
    have hge' : ¬ 1 ≤ ttl.val := by
      intro hc; apply hge; show (1#u64 : U64).val ≤ ttl.val; omega
    simp [hge']

-- 2. Server-clock expiry characterization
theorem approval_is_expired_iff (created_at ttl_secs server_now : U64) :
    p4k_approval_is_expired created_at ttl_secs server_now =
      ok (decide (server_now.val < created_at.val ∨ server_now.val - created_at.val ≥ ttl_secs.val)) := by
  unfold p4k_approval_is_expired
  congr 1
  by_cases hlt : server_now.val < created_at.val
  · have hlt' : server_now < created_at := hlt
    simp [hlt', hlt]
  · have hlt' : ¬ (server_now < created_at) := hlt
    have hle : created_at.val ≤ server_now.val := by omega
    have hsub := u64_sub_val server_now created_at hle
    have hge_iff : (Pion.U64.sub server_now created_at >= ttl_secs) ↔ (server_now.val - created_at.val ≥ ttl_secs.val) := by
      show ttl_secs.val ≤ (Pion.U64.sub server_now created_at).val ↔ _
      rw [hsub]
    simp only [hlt', hlt, decide_false, Bool.false_or, false_or]
    exact decide_eq_decide.2 hge_iff

-- 3. Single-commit-point irreversibility: ANY terminal state (`Approved`/`Denied`/`Expired`/`Cancelled`)
-- ALWAYS rejects EVERY subsequent decision with `Err(.AlreadyDecided)`.
theorem approval_terminal_irreversible
    (state : KernelApprovalState) (req : KernelApprovalRequest)
    (decision : ApprovalDecisionP4) (decided_by : Str) (server_now : U64)
    (approver_sig_valid : Bool) (revoked_callers revoked_grants : Pion.Array Str)
    (hterm : state.status ≠ .Pending) :
    p4k_decide_approval_cas state req decision decided_by server_now approver_sig_valid revoked_callers revoked_grants =
      ok (.Err .AlreadyDecided) := by
  unfold p4k_decide_approval_cas
  have hne : Rt.eq state.status .Pending = false := (rt_eq_false_iff _ _).2 hterm
  rw [hne, Bool.not_false, ite_eq_left rfl]

-- 4. Any successful `p4k_decide_approval_cas` lands in a strictly terminal status (`≠ .Pending`).
theorem approval_decide_ok_is_terminal
    (state next : KernelApprovalState) (req : KernelApprovalRequest)
    (decision : ApprovalDecisionP4) (decided_by : Str) (server_now : U64)
    (approver_sig_valid : Bool) (revoked_callers revoked_grants : Pion.Array Str)
    (hok : p4k_decide_approval_cas state req decision decided_by server_now approver_sig_valid revoked_callers revoked_grants =
      ok (.Ok next)) :
    next.status ≠ .Pending ∧
    (decision = .Approved → next.status = .Approved) ∧
    (decision = .Denied → next.status = .Denied) ∧
    (decision = .Expired → next.status = .Expired) ∧
    (decision = .Cancelled → next.status = .Cancelled) := by
  unfold p4k_decide_approval_cas at hok
  by_cases h1 : (!Rt.eq state.status .Pending) = true
  · rw [ite_eq_left h1] at hok; exact (ok_err_ne_ok hok).elim
  rw [ite_eq_right h1] at hok
  by_cases h2 : (((((((!Rt.eq req.req_id state.req_id) || (!Rt.eq req.vault_id state.vault_id)) || (!Rt.eq req.caller_id state.caller_id)) || (req.created_at != state.created_at)) || (req.ttl_secs != state.ttl_secs)) || (req.has_plugin_grant != state.has_plugin_grant)) || (!Rt.eq req.plugin_grant_id state.plugin_grant_id)) = true
  · rw [ite_eq_left h2] at hok; exact (ok_err_ne_ok hok).elim
  rw [ite_eq_right h2] at hok
  rw [approval_ttl_valid_iff, b_ok] at hok
  split at hok; · exact (ok_err_ne_ok hok).elim
  rw [approval_is_expired_iff, b_ok] at hok
  cases decision with
  | Expired =>
    dsimp only at hok
    split at hok; · exact (ok_err_ne_ok hok).elim
    have hEq := ok_ok_inj hok; subst hEq
    exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), fun _ => rfl, (by intro h; cases h)⟩
  | Cancelled =>
    dsimp only at hok
    split at hok; · exact (ok_err_ne_ok hok).elim
    split at hok; · exact (ok_err_ne_ok hok).elim
    have hEq := ok_ok_inj hok; subst hEq
    exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), fun _ => rfl⟩
  | Denied =>
    dsimp only at hok
    split at hok; · exact (ok_err_ne_ok hok).elim
    split at hok; · exact (ok_err_ne_ok hok).elim
    have hEq := ok_ok_inj hok; subst hEq
    exact ⟨(by intro h; cases h), (by intro h; cases h), fun _ => rfl, (by intro h; cases h), (by intro h; cases h)⟩
  | Approved =>
    dsimp only at hok
    split at hok; · exact (ok_err_ne_ok hok).elim
    split at hok; · exact (ok_err_ne_ok hok).elim
    split at hok; · exact (ok_err_ne_ok hok).elim
    split at hok; · exact (ok_err_ne_ok hok).elim
    split at hok; · exact (ok_err_ne_ok hok).elim
    obtain ⟨brc, _, hok⟩ := bind_eq_ok hok
    split at hok; · exact (ok_err_ne_ok hok).elim
    cases hg : state.has_plugin_grant
    · rw [hg] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have hEq := ok_ok_inj hok; subst hEq
      exact ⟨(by intro h; cases h), fun _ => rfl, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
    · rw [hg] at hok; simp only [↓reduceIte] at hok
      split at hok; · exact (ok_err_ne_ok hok).elim
      obtain ⟨brg, _, hok⟩ := bind_eq_ok hok
      split at hok; · exact (ok_err_ne_ok hok).elim
      have hEq := ok_ok_inj hok; subst hEq
      exact ⟨(by intro h; cases h), fun _ => rfl, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩

-- 5. Dual-end concurrent CAS single-winner theorem:
theorem approval_dual_end_cas_single_winner
    (state winner : KernelApprovalState)
    (req1 req2 : KernelApprovalRequest)
    (d1 d2 : ApprovalDecisionP4) (by1 by2 : Str) (t1 t2 : U64)
    (sig1 sig2 : Bool) (rc1 rg1 rc2 rg2 : Pion.Array Str)
    (hwin : p4k_decide_approval_cas state req1 d1 by1 t1 sig1 rc1 rg1 = ok (.Ok winner)) :
    p4k_decide_approval_cas winner req2 d2 by2 t2 sig2 rc2 rg2 = ok (.Err .AlreadyDecided) := by
  have hterm := (approval_decide_ok_is_terminal state winner req1 d1 by1 t1 sig1 rc1 rg1 hwin).1
  exact approval_terminal_irreversible winner req2 d2 by2 t2 sig2 rc2 rg2 hterm

-- 6. Hard TTL bounds and submission clock window on submission and approval
theorem approval_submit_rejects_bad_ttl
    (req : KernelApprovalRequest) (server_now : U64) (rc rg : Pion.Array Str)
    (hbad : req.ttl_secs.val = 0 ∨ req.ttl_secs.val > 86400) :
    p4k_submit_approval req server_now rc rg = ok (.Err .InvalidFormat) := by
  unfold p4k_submit_approval
  rw [approval_ttl_valid_iff, b_ok]
  have hf : decide (1 ≤ req.ttl_secs.val ∧ req.ttl_secs.val ≤ 86400) = false :=
    decide_eq_false (by omega)
  rw [hf, Bool.not_false, ite_eq_left rfl]

theorem approval_submit_rejects_expired_or_future
    (req : KernelApprovalRequest) (server_now : U64) (rc rg : Pion.Array Str)
    (httl : 1 ≤ req.ttl_secs.val ∧ req.ttl_secs.val ≤ 86400)
    (hexp : server_now.val < req.created_at.val ∨ server_now.val - req.created_at.val ≥ req.ttl_secs.val) :
    p4k_submit_approval req server_now rc rg = ok (.Err .RequestExpired) := by
  unfold p4k_submit_approval
  rw [approval_ttl_valid_iff, b_ok, decide_eq_true httl, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [approval_is_expired_iff, b_ok, decide_eq_true hexp, ite_eq_left rfl]

theorem approval_decide_rejects_bad_ttl
    (state : KernelApprovalState) (req : KernelApprovalRequest)
    (decision : ApprovalDecisionP4) (decided_by : Str) (server_now : U64)
    (approver_sig_valid : Bool) (rc rg : Pion.Array Str)
    (hbad : state.ttl_secs.val = 0 ∨ state.ttl_secs.val > 86400) :
    ∃ err, p4k_decide_approval_cas state req decision decided_by server_now approver_sig_valid rc rg = ok (.Err err) := by
  unfold p4k_decide_approval_cas
  by_cases h1 : (!Rt.eq state.status .Pending) = true
  · rw [ite_eq_left h1]; exact ⟨.AlreadyDecided, rfl⟩
  rw [ite_eq_right h1]
  by_cases h2 : (((((((!Rt.eq req.req_id state.req_id) || (!Rt.eq req.vault_id state.vault_id)) || (!Rt.eq req.caller_id state.caller_id)) || (req.created_at != state.created_at)) || (req.ttl_secs != state.ttl_secs)) || (req.has_plugin_grant != state.has_plugin_grant)) || (!Rt.eq req.plugin_grant_id state.plugin_grant_id)) = true
  · rw [ite_eq_left h2]; exact ⟨.InvalidFormat, rfl⟩
  rw [ite_eq_right h2]
  rw [approval_ttl_valid_iff, b_ok]
  have hf : decide (1 ≤ state.ttl_secs.val ∧ state.ttl_secs.val ≤ 86400) = false :=
    decide_eq_false (by omega)
  rw [hf, Bool.not_false, ite_eq_left rfl]
  exact ⟨.InvalidFormat, rfl⟩

-- 7. Expired request can NEVER be approved (by server clock)
theorem approval_expired_cannot_be_approved
    (state : KernelApprovalState) (req : KernelApprovalRequest)
    (decided_by : Str) (server_now : U64) (approver_sig_valid : Bool) (rc rg : Pion.Array Str)
    (hexp : server_now.val < state.created_at.val ∨ server_now.val - state.created_at.val ≥ state.ttl_secs.val) :
    ∃ err, p4k_decide_approval_cas state req .Approved decided_by server_now approver_sig_valid rc rg = ok (.Err err) ∧
      (state.status = .Pending →
       req.req_id = state.req_id → req.vault_id = state.vault_id → req.caller_id = state.caller_id →
       req.created_at = state.created_at → req.ttl_secs = state.ttl_secs →
       req.has_plugin_grant = state.has_plugin_grant → req.plugin_grant_id = state.plugin_grant_id →
       1 ≤ state.ttl_secs.val ∧ state.ttl_secs.val ≤ 86400 →
       err = .RequestExpired) := by
  unfold p4k_decide_approval_cas
  by_cases hnp : (!Rt.eq state.status .Pending) = true
  · rw [ite_eq_left hnp]
    refine ⟨.AlreadyDecided, rfl, ?_⟩
    intro hp; rw [hp, rt_eq_self] at hnp; cases hnp
  rw [ite_eq_right hnp]
  by_cases hbind : (((((((!Rt.eq req.req_id state.req_id) || (!Rt.eq req.vault_id state.vault_id)) || (!Rt.eq req.caller_id state.caller_id)) || (req.created_at != state.created_at)) || (req.ttl_secs != state.ttl_secs)) || (req.has_plugin_grant != state.has_plugin_grant)) || (!Rt.eq req.plugin_grant_id state.plugin_grant_id)) = true
  · rw [ite_eq_left hbind]
    refine ⟨.InvalidFormat, rfl, ?_⟩
    intro _ h1 h2 h3 h4 h5 h6 h7 _
    simp [h1, h2, h3, h4, h5, h6, h7, rt_eq_self] at hbind
  rw [ite_eq_right hbind, approval_ttl_valid_iff, b_ok]
  by_cases hnttl : (!decide (1 ≤ state.ttl_secs.val ∧ state.ttl_secs.val ≤ 86400)) = true
  · rw [ite_eq_left hnttl]
    refine ⟨.InvalidFormat, rfl, ?_⟩
    intro _ _ _ _ _ _ _ _ httl
    simp [httl] at hnttl
  rw [ite_eq_right hnttl, approval_is_expired_iff, b_ok]
  dsimp only
  rw [decide_eq_true hexp, ite_eq_left rfl]
  exact ⟨.RequestExpired, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

-- 8. Memory-only ephemeral key, registration, clock window, and dual-signature mandatory constraints
theorem approval_submit_requires_memory_ephemeral_and_auth
    (req : KernelApprovalRequest) (server_now : U64) (rc rg : Pion.Array Str) (next : KernelApprovalState)
    (hok : p4k_submit_approval req server_now rc rg = ok (.Ok next)) :
    1 ≤ req.ttl_secs.val ∧ req.ttl_secs.val ≤ 86400 ∧
    req.created_at.val ≤ server_now.val ∧ server_now.val - req.created_at.val < req.ttl_secs.val ∧
    req.eph_is_memory_only = true ∧
    req.req_eph_pk_hash ≠ Str.lit "" ∧
    req.req_eph_pk_hash ≠ req.caller_disk_pk_hash ∧
    req.caller_registered = true ∧
    req.caller_sig_valid = true ∧
    next.status = .Pending := by
  unfold p4k_submit_approval at hok
  rw [approval_ttl_valid_iff, b_ok] at hok
  split at hok; · exact (ok_err_ne_ok hok).elim
  next httl =>
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at httl
    rw [approval_is_expired_iff, b_ok] at hok
    split at hok; · exact (ok_err_ne_ok hok).elim
    next hnexp =>
      simp only [decide_eq_true_eq, not_or] at hnexp
      split at hok; · exact (ok_err_ne_ok hok).elim
      next heph =>
        split at hok; · exact (ok_err_ne_ok hok).elim
        next hpk =>
          simp only [Bool.or_eq_true, not_or] at hpk
          have hne_empty : req.req_eph_pk_hash ≠ Str.lit "" :=
            fun he => hpk.1 ((rt_eq_true_iff _ _).2 he)
          have hne_disk : req.req_eph_pk_hash ≠ req.caller_disk_pk_hash :=
            fun he => hpk.2 ((rt_eq_true_iff _ _).2 he)
          split at hok; · exact (ok_err_ne_ok hok).elim
          next hreg =>
            split at hok; · exact (ok_err_ne_ok hok).elim
            next hcsig =>
              obtain ⟨brc, _, hok⟩ := bind_eq_ok hok
              split at hok; · exact (ok_err_ne_ok hok).elim
              cases hg : req.has_plugin_grant
              · rw [hg] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
                have hEq := ok_ok_inj hok; subst hEq
                exact ⟨httl.1, httl.2, by omega, by omega, by cases h : req.eph_is_memory_only <;> simp_all,
                  hne_empty, hne_disk, by cases h : req.caller_registered <;> simp_all,
                  by cases h : req.caller_sig_valid <;> simp_all, rfl⟩
              · rw [hg] at hok; simp only [↓reduceIte] at hok
                split at hok; · exact (ok_err_ne_ok hok).elim
                obtain ⟨brg, _, hok⟩ := bind_eq_ok hok
                split at hok; · exact (ok_err_ne_ok hok).elim
                have hEq := ok_ok_inj hok; subst hEq
                exact ⟨httl.1, httl.2, by omega, by omega, by cases h : req.eph_is_memory_only <;> simp_all,
                  hne_empty, hne_disk, by cases h : req.caller_registered <;> simp_all,
                  by cases h : req.caller_sig_valid <;> simp_all, rfl⟩

theorem approval_approve_enforces_all_security_invariants
    (state next : KernelApprovalState) (req : KernelApprovalRequest)
    (decided_by : Str) (server_now : U64) (approver_sig_valid : Bool)
    (rc rg : Pion.Array Str)
    (hrc_len : rc.val.length ≤ 2147483647) (hrg_len : rg.val.length ≤ 2147483647)
    (hok : p4k_decide_approval_cas state req .Approved decided_by server_now approver_sig_valid rc rg = ok (.Ok next)) :
    state.status = .Pending ∧
    next.status = .Approved ∧
    1 ≤ state.ttl_secs.val ∧ state.ttl_secs.val ≤ 86400 ∧
    state.created_at.val ≤ server_now.val ∧ server_now.val - state.created_at.val < state.ttl_secs.val ∧
    req.eph_is_memory_only = true ∧
    req.req_eph_pk_hash ≠ Str.lit "" ∧
    req.req_eph_pk_hash ≠ req.caller_disk_pk_hash ∧
    req.caller_registered = true ∧
    req.caller_sig_valid = true ∧
    approver_sig_valid = true ∧
    state.caller_id ∉ rc.val ∧
    (state.has_plugin_grant = true → state.plugin_grant_id ≠ Str.lit "" ∧ state.plugin_grant_id ∉ rg.val) := by
  unfold p4k_decide_approval_cas at hok
  by_cases hpend : (!Rt.eq state.status .Pending) = true
  · rw [ite_eq_left hpend] at hok; exact (ok_err_ne_ok hok).elim
  rw [ite_eq_right hpend] at hok
  have hst : state.status = .Pending := by
    cases h : Rt.eq state.status .Pending
    · rw [h] at hpend; exact absurd rfl hpend
    · exact (rt_eq_true_iff _ _).1 h
  by_cases hbind : (((((((!Rt.eq req.req_id state.req_id) || (!Rt.eq req.vault_id state.vault_id)) || (!Rt.eq req.caller_id state.caller_id)) || (req.created_at != state.created_at)) || (req.ttl_secs != state.ttl_secs)) || (req.has_plugin_grant != state.has_plugin_grant)) || (!Rt.eq req.plugin_grant_id state.plugin_grant_id)) = true
  · rw [ite_eq_left hbind] at hok; exact (ok_err_ne_ok hok).elim
  rw [ite_eq_right hbind, approval_ttl_valid_iff, b_ok] at hok
  split at hok; · exact (ok_err_ne_ok hok).elim
  next httl =>
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at httl
    rw [approval_is_expired_iff, b_ok] at hok
    dsimp only at hok
    split at hok; · exact (ok_err_ne_ok hok).elim
    next hnexp =>
      simp only [decide_eq_true_eq, not_or] at hnexp
      split at hok; · exact (ok_err_ne_ok hok).elim
      next heph =>
        split at hok; · exact (ok_err_ne_ok hok).elim
        next hpk =>
          simp only [Bool.or_eq_true, not_or] at hpk
          have hne_empty : req.req_eph_pk_hash ≠ Str.lit "" :=
            fun he => hpk.1 ((rt_eq_true_iff _ _).2 he)
          have hne_disk : req.req_eph_pk_hash ≠ req.caller_disk_pk_hash :=
            fun he => hpk.2 ((rt_eq_true_iff _ _).2 he)
          split at hok; · exact (ok_err_ne_ok hok).elim
          next hreg =>
            split at hok; · exact (ok_err_ne_ok hok).elim
            next hsigs =>
              rw [p4k_str_in_list_eq rc state.caller_id hrc_len, b_ok] at hok
              split at hok; · exact (ok_err_ne_ok hok).elim
              next hrc_not =>
                have hcaller_ok : state.caller_id ∉ rc.val := by
                  intro hmem
                  have ht : rc.val.any (fun s => Rt.eq s state.caller_id) = true :=
                    List.any_eq_true.2 ⟨state.caller_id, hmem, rt_eq_self _⟩
                  exact hrc_not ht
                cases hg : state.has_plugin_grant
                · rw [hg] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
                  have hEq := ok_ok_inj hok; subst hEq
                  refine ⟨hst, rfl, httl.1, httl.2, by omega, by omega,
                    by cases h : req.eph_is_memory_only <;> simp_all,
                    hne_empty, hne_disk,
                    by cases h : req.caller_registered <;> simp_all,
                    by cases h : req.caller_sig_valid <;> simp_all,
                    by cases h : approver_sig_valid <;> simp_all,
                    hcaller_ok, by intro h; cases h⟩
                · rw [hg] at hok; simp only [↓reduceIte] at hok
                  split at hok; · exact (ok_err_ne_ok hok).elim
                  next hg_ne =>
                    have hgid_ne : state.plugin_grant_id ≠ Str.lit "" :=
                      fun he => hg_ne ((rt_eq_true_iff _ _).2 he)
                    rw [p4k_str_in_list_eq rg state.plugin_grant_id hrg_len, b_ok] at hok
                    split at hok; · exact (ok_err_ne_ok hok).elim
                    next hrg_not =>
                      have hEq := ok_ok_inj hok; subst hEq
                      have hgrant_ok : state.plugin_grant_id ∉ rg.val := by
                        intro hmem
                        have ht : rg.val.any (fun s => Rt.eq s state.plugin_grant_id) = true :=
                          List.any_eq_true.2 ⟨state.plugin_grant_id, hmem, rt_eq_self _⟩
                        exact hrg_not ht
                      refine ⟨hst, rfl, httl.1, httl.2, by omega, by omega,
                        by cases h : req.eph_is_memory_only <;> simp_all,
                        hne_empty, hne_disk,
                        by cases h : req.caller_registered <;> simp_all,
                        by cases h : req.caller_sig_valid <;> simp_all,
                        by cases h : approver_sig_valid <;> simp_all,
                        hcaller_ok, fun _ => ⟨hgid_ne, hgrant_ok⟩⟩

-- 9. Revocation completeness corollaries
theorem approval_revoked_caller_always_rejected_submit
    (req : KernelApprovalRequest) (server_now : U64) (rc rg : Pion.Array Str)
    (hrc_len : rc.val.length ≤ 2147483647)
    (hrev : req.caller_id ∈ rc.val) :
    ∀ next, p4k_submit_approval req server_now rc rg ≠ ok (.Ok next) := by
  intro next hok
  unfold p4k_submit_approval at hok
  rw [approval_ttl_valid_iff, b_ok] at hok
  split at hok; · exact ok_err_ne_ok hok
  rw [approval_is_expired_iff, b_ok] at hok
  split at hok; · exact ok_err_ne_ok hok
  split at hok; · exact ok_err_ne_ok hok
  split at hok; · exact ok_err_ne_ok hok
  split at hok; · exact ok_err_ne_ok hok
  split at hok; · exact ok_err_ne_ok hok
  rw [p4k_str_in_list_eq rc req.caller_id hrc_len, b_ok] at hok
  have ht : rc.val.any (fun s => Rt.eq s req.caller_id) = true :=
    List.any_eq_true.2 ⟨req.caller_id, hrev, rt_eq_self _⟩
  rw [ht, ite_eq_left rfl] at hok
  exact ok_err_ne_ok hok

theorem approval_revoked_grant_always_rejected_submit
    (req : KernelApprovalRequest) (server_now : U64) (rc rg : Pion.Array Str)
    (hrc_len : rc.val.length ≤ 2147483647) (hrg_len : rg.val.length ≤ 2147483647)
    (hhas : req.has_plugin_grant = true) (hrev : req.plugin_grant_id ∈ rg.val) :
    ∀ next, p4k_submit_approval req server_now rc rg ≠ ok (.Ok next) := by
  intro next hok
  unfold p4k_submit_approval at hok
  rw [approval_ttl_valid_iff, b_ok] at hok
  split at hok; · exact ok_err_ne_ok hok
  rw [approval_is_expired_iff, b_ok] at hok
  split at hok; · exact ok_err_ne_ok hok
  split at hok; · exact ok_err_ne_ok hok
  split at hok; · exact ok_err_ne_ok hok
  split at hok; · exact ok_err_ne_ok hok
  split at hok; · exact ok_err_ne_ok hok
  rw [p4k_str_in_list_eq rc req.caller_id hrc_len, b_ok] at hok
  split at hok; · exact ok_err_ne_ok hok
  split at hok; · exact ok_err_ne_ok hok
  rw [p4k_str_in_list_eq rg req.plugin_grant_id hrg_len, b_ok] at hok
  have ht : rg.val.any (fun s => Rt.eq s req.plugin_grant_id) = true :=
    List.any_eq_true.2 ⟨req.plugin_grant_id, hrev, rt_eq_self _⟩
  rw [ht] at hok
  rw [ite_eq_left rfl] at hok
  exact ok_err_ne_ok hok

theorem approval_revoked_caller_always_rejected_approve
    (state : KernelApprovalState) (req : KernelApprovalRequest)
    (decided_by : Str) (server_now : U64) (approver_sig_valid : Bool)
    (rc rg : Pion.Array Str)
    (hrc_len : rc.val.length ≤ 2147483647) (hrg_len : rg.val.length ≤ 2147483647)
    (hrev : state.caller_id ∈ rc.val) :
    ∀ next, p4k_decide_approval_cas state req .Approved decided_by server_now approver_sig_valid rc rg ≠ ok (.Ok next) := by
  intro next hok
  have h := approval_approve_enforces_all_security_invariants state next req decided_by server_now approver_sig_valid rc rg hrc_len hrg_len hok
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.1 hrev

theorem approval_revoked_grant_always_rejected_approve
    (state : KernelApprovalState) (req : KernelApprovalRequest)
    (decided_by : Str) (server_now : U64) (approver_sig_valid : Bool)
    (rc rg : Pion.Array Str)
    (hrc_len : rc.val.length ≤ 2147483647) (hrg_len : rg.val.length ≤ 2147483647)
    (hhas : state.has_plugin_grant = true) (hrev : state.plugin_grant_id ∈ rg.val) :
    ∀ next, p4k_decide_approval_cas state req .Approved decided_by server_now approver_sig_valid rc rg ≠ ok (.Ok next) := by
  intro next hok
  have h := approval_approve_enforces_all_security_invariants state next req decided_by server_now approver_sig_valid rc rg hrc_len hrg_len hok
  exact (h.2.2.2.2.2.2.2.2.2.2.2.2.2 hhas).2 hrev

end DropPassProofs.Approvals
