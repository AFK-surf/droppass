import DropPassProofs.MembersApprovalsRefine
import DropPassProofs.MembersProofs
import DropPassProofs.ApprovalsProofs
import DropPassProofs.MigrationProofs

/-!
End-to-end program-level theorems over the ACTUAL `pionc extract-lean` output
(`Px.droppass_profile4.*`), obtained by composing the `prefine` heap refinement
proofs (`DropPassProofs.MembersApprovalsRefine`) with the pure model theorems
(`MembersProofs`, `ApprovalsProofs`, `MigrationProofs`).
-/
open PionLean.Sem Aeneas
open Aeneas.Std hiding Str
open droppass_profile4

noncomputable section

namespace DropPassProofs.Program
variable {Γ : Ctx} {H : Heap}

def toRes {α β : Type} : α ⊕ β → Pion.Res α β
  | .inl x => .Ok x
  | .inr e => .Err e

theorem resPlainSame {α β : Type} [Plain α] [Plain β] {H' : Heap} {F : Locs}
    {a : Pion.Res α β} {b : α ⊕ β} (h : Rep.rel H' F a b) : a = toRes b := by
  cases a <;> cases b <;> first | exact h.elim | exact congrArg _ h

-- ============================================================================
-- Q1 PROGRAM THEOREMS (`Px.droppass_profile4.*`)
-- ============================================================================

/-- Extracted `Px.droppass_profile4.p4k_verify_key_against_pins_and_members` ALWAYS returns
    `Sum.inr (.PinnedKeyMismatch sub)` when an active member's keys or `key_version` differ
    without recovery endorsement (and `kv ≥ m.key_version`). -/
theorem verify_key_active_member_mismatch_program
    {F_m F_p : Locs}
    {members : Pion.Array KernelMember} {members' : Arr KernelMember}
    {pins : Pion.Array PinnedMemberKey} {pins' : Arr PinnedMemberKey}
    {sub enc sign rec : Str} {kv : U64}
    (hm : H.rep F_m members members') (hp : H.rep F_p pins pins')
    (hm_len : members.val.length ≤ 2147483647)
    (hu : Members.UniqueMemberSubs members.val)
    (hkv_pos : 1 ≤ kv.val)
    (m : KernelMember) (hmem : m ∈ members.val) (hsub : m.sub = sub)
    (hkv_ge : m.key_version.val ≤ kv.val)
    (hdiff : ¬ Members.MemberMatchesKeys m enc sign rec kv) :
    Triple Γ (Px.droppass_profile4.p4k_verify_key_against_pins_and_members members' pins' sub enc sign rec kv false) H
      fun r H' => Heap.To .none H H' ∧ r = Sum.inr (.PinnedKeyMismatch sub) := by
  have hm_eq := Members.verify_key_active_member_mismatch members pins sub enc sign rec kv hm_len hu hkv_pos m hmem hsub hkv_ge hdiff
  refine Triple.mono (Px.droppass_profile4.p4k_verify_key_against_pins_and_members.ref hm hp) ?_
  rintro b H' ⟨a, ha, ht, F', hr, _⟩
  have heq : a = .Err (.PinnedKeyMismatch sub) := Refines.okInj (ha.symm.trans hm_eq)
  have htr : a = toRes b := resPlainSame hr.rel
  rw [heq] at htr
  cases b with
  | inl _ => cases htr
  | inr e => injection htr with he; exact ⟨ht, congrArg Sum.inr he.symm⟩

/-- Extracted `Px.droppass_profile4.p4k_verify_key_against_pins_and_members` ALWAYS returns
    `Sum.inr .RollbackDetected` when `key_version` rolls back against an active member
    (strictly less without endorsement, or less-than-or-equal with endorsement). -/
theorem verify_key_active_member_rollback_program
    {F_m F_p : Locs}
    {members : Pion.Array KernelMember} {members' : Arr KernelMember}
    {pins : Pion.Array PinnedMemberKey} {pins' : Arr PinnedMemberKey}
    {sub enc sign rec : Str} {kv : U64} {recovery_endorsed : Bool}
    (hm : H.rep F_m members members') (hp : H.rep F_p pins pins')
    (hm_len : members.val.length ≤ 2147483647)
    (hu : Members.UniqueMemberSubs members.val)
    (hkv_pos : 1 ≤ kv.val)
    (m : KernelMember) (hmem : m ∈ members.val) (hsub : m.sub = sub)
    (hroll : if recovery_endorsed then kv.val ≤ m.key_version.val else kv.val < m.key_version.val) :
    Triple Γ (Px.droppass_profile4.p4k_verify_key_against_pins_and_members members' pins' sub enc sign rec kv recovery_endorsed) H
      fun r H' => Heap.To .none H H' ∧ r = Sum.inr .RollbackDetected := by
  have hm_eq := Members.verify_key_active_member_rollback_rejected members pins sub enc sign rec kv recovery_endorsed hm_len hu hkv_pos m hmem hsub hroll
  refine Triple.mono (Px.droppass_profile4.p4k_verify_key_against_pins_and_members.ref hm hp) ?_
  rintro b H' ⟨a, ha, ht, F', hr, _⟩
  have heq : a = .Err .RollbackDetected := Refines.okInj (ha.symm.trans hm_eq)
  have htr : a = toRes b := resPlainSame hr.rel
  rw [heq] at htr
  cases b with
  | inl _ => cases htr
  | inr e => injection htr with he; exact ⟨ht, congrArg Sum.inr he.symm⟩

/-- Extracted `Px.droppass_profile4.p4k_verify_key_against_pins_and_members` ALWAYS rejects
    (`PinnedKeyMismatch` or `RollbackDetected`) when a historical (even removed!) pinned member's
    keys or `key_version` differ without recovery endorsement. -/
theorem verify_key_historical_pin_mismatch_program
    {F_m F_p : Locs}
    {members : Pion.Array KernelMember} {members' : Arr KernelMember}
    {pins : Pion.Array PinnedMemberKey} {pins' : Arr PinnedMemberKey}
    {sub enc sign rec : Str} {kv : U64}
    (hm : H.rep F_m members members') (hp : H.rep F_p pins pins')
    (hm_len : members.val.length ≤ 2147483647)
    (hp_len : pins.val.length ≤ 2147483647)
    (hup : Members.UniquePinSubs pins.val)
    (hkv_pos : 1 ≤ kv.val)
    (pin : PinnedMemberKey) (hpin : pin ∈ pins.val) (hsub : pin.sub = sub)
    (hkv_ge : pin.key_version.val ≤ kv.val)
    (hdiff : ¬ Members.PinMatches pin enc sign rec kv) :
    Triple Γ (Px.droppass_profile4.p4k_verify_key_against_pins_and_members members' pins' sub enc sign rec kv false) H
      fun r H' => Heap.To .none H H' ∧
        (r = Sum.inr (.PinnedKeyMismatch sub) ∨ r = Sum.inr .RollbackDetected) := by
  obtain ⟨err, hm_eq, herr⟩ :=
    Members.verify_key_historical_pin_mismatch members pins sub enc sign rec kv hm_len hp_len hup hkv_pos pin hpin hsub hkv_ge hdiff
  refine Triple.mono (Px.droppass_profile4.p4k_verify_key_against_pins_and_members.ref hm hp) ?_
  rintro b H' ⟨a, ha, ht, F', hr, _⟩
  have heq : a = .Err err := Refines.okInj (ha.symm.trans hm_eq)
  have htr : a = toRes b := resPlainSame hr.rel
  rw [heq] at htr
  cases b with
  | inl _ => cases htr
  | inr e =>
    injection htr with he
    rcases herr with rfl | rfl
    · exact ⟨ht, Or.inl (congrArg Sum.inr he.symm)⟩
    · exact ⟨ht, Or.inr (congrArg Sum.inr he.symm)⟩

/-- Extracted `Px.droppass_profile4.p4k_change_member_role` ALWAYS rejects a regular `.Member` actor. -/
theorem change_role_member_unauthorized_program
    {F_m : Locs} {members : Pion.Array KernelMember} {members' : Arr KernelMember}
    {actor_sub target_sub : Str} {new_role : MemberRole}
    (hm : H.rep F_m members members')
    (hm_len : members.val.length ≤ 2147483647)
    (hu : Members.UniqueMemberSubs members.val)
    (a : KernelMember) (ha : a ∈ members.val) (hsub : a.sub = actor_sub) (hrole : a.role = .Member) :
    Triple Γ (Px.droppass_profile4.p4k_change_member_role members' actor_sub target_sub new_role) H
      fun r H' => Heap.To .none H H' ∧ r = Sum.inr .Unauthorized := by
  have hm_eq := Members.change_role_member_always_unauthorized members actor_sub target_sub new_role hm_len hu a ha hsub hrole
  refine Triple.mono (Px.droppass_profile4.p4k_change_member_role.ref hm) ?_
  rintro b H' ⟨x, hx, ht, F', hr, _⟩
  have heq : x = .Err .Unauthorized := Refines.okInj (hx.symm.trans hm_eq)
  subst heq
  cases b with
  | inl _ => exact hr.rel.elim
  | inr e => exact ⟨ht, congrArg Sum.inr hr.rel.symm⟩

/-- Extracted `Px.droppass_profile4.p4k_change_member_role` ALWAYS rejects an `.Admin` demoting/promoting an `.Owner`. -/
theorem change_role_admin_cannot_touch_owner_program
    {F_m : Locs} {members : Pion.Array KernelMember} {members' : Arr KernelMember}
    {actor_sub target_sub : Str} {new_role : MemberRole}
    (hm : H.rep F_m members members')
    (hm_len : members.val.length ≤ 2147483647)
    (hu : Members.UniqueMemberSubs members.val)
    (a t : KernelMember) (ha : a ∈ members.val) (hasub : a.sub = actor_sub) (harole : a.role = .Admin)
    (ht : t ∈ members.val) (htsub : t.sub = target_sub) (htouch : t.role = .Owner ∨ new_role = .Owner) :
    Triple Γ (Px.droppass_profile4.p4k_change_member_role members' actor_sub target_sub new_role) H
      fun r H' => Heap.To .none H H' ∧ r = Sum.inr .Unauthorized := by
  have hm_eq := Members.change_role_admin_cannot_touch_owner members actor_sub target_sub new_role hm_len hu a t ha hasub harole ht htsub htouch
  refine Triple.mono (Px.droppass_profile4.p4k_change_member_role.ref hm) ?_
  rintro b H' ⟨x, hx, ht', F', hr, _⟩
  have heq : x = .Err .Unauthorized := Refines.okInj (hx.symm.trans hm_eq)
  subst heq
  cases b with
  | inl _ => exact hr.rel.elim
  | inr e => exact ⟨ht', congrArg Sum.inr hr.rel.symm⟩

/-- Extracted `Px.droppass_profile4.p4k_batch_remove_and_rekey` safety theorem:
    strict epoch/rev bump, `rekey_pending = false`, ≥ 1 Owner, zero key leakage to removed or unpinned
    survivors, current-epoch coverage, pruned historical epoch key retention within `[min_retained_epoch, key_epoch]`,
    and `min_retained_epoch ≤ epoch ≤ next_epoch` across all output epoch keys. -/
theorem batch_rekey_master_safety_program
    {F_m F_pr F_er F_p F_ek : Locs}
    {key_epoch manifest_rev min_retained_epoch : U64}
    {members : Pion.Array KernelMember} {members' : Arr KernelMember}
    {pending_removals : Pion.Array Str} {pending_removals' : Arr Str}
    {extra_removals : Pion.Array Str} {extra_removals' : Arr Str}
    {pins : Pion.Array PinnedMemberKey} {pins' : Arr PinnedMemberKey}
    {epoch_keys : Pion.Array KernelEpochKeyRef} {epoch_keys' : Arr KernelEpochKeyRef}
    {actor_sub : Str} {has_promote : Bool} {promote_owner_sub : Str}
    (hm : H.rep F_m members members')
    (hpr : H.rep F_pr pending_removals pending_removals')
    (her : H.rep F_er extra_removals extra_removals')
    (hp : H.rep F_p pins pins')
    (hek : H.rep F_ek epoch_keys epoch_keys')
    (hm_len : members.val.length ≤ 2147483647)
    (hpr_len : pending_removals.val.length ≤ 2147483647)
    (her_len : extra_removals.val.length ≤ 2147483647)
    (hp_len : pins.val.length ≤ 2147483647)
    (hek_len : epoch_keys.val.length ≤ 2147483647) :
    Triple Γ (Px.droppass_profile4.p4k_batch_remove_and_rekey key_epoch manifest_rev min_retained_epoch
      members' pending_removals' extra_removals' pins' epoch_keys' actor_sub has_promote promote_owner_sub) H
      fun r H' => Heap.To .none H H' ∧
        ∀ plan fm' nk', r = Sum.inl (plan, fm', nk') →
          ∃ (fm : Pion.Array KernelMember) (nk : Pion.Array KernelEpochKeyRef) (F_out : Locs),
            H'.rep F_out (plan, fm, nk) (plan, fm', nk') ∧
            plan.next_epoch.val = key_epoch.val + 1 ∧
            plan.next_manifest_rev.val = manifest_rev.val + 1 ∧
            plan.rekey_pending = false ∧
            (∃ o ∈ fm.val, o.role = .Owner) ∧
            (∀ wk ∈ nk.val, wk.sub ∉ pending_removals.val ∧ wk.sub ∉ extra_removals.val) ∧
            (∀ wk ∈ nk.val, ∃ pin ∈ pins.val, pin.sub = wk.sub) ∧
            (∀ s ∈ fm.val, Pt.droppass_profile4.KernelEpochKeyRef.mk s.sub plan.next_epoch (Str.lit "") ∈ nk.val) ∧
            (∀ wk ∈ epoch_keys.val, min_retained_epoch.val ≤ wk.epoch.val → wk.epoch.val ≤ key_epoch.val →
              (∃ s ∈ fm.val, s.sub = wk.sub) → wk ∈ nk.val) ∧
            (1 ≤ min_retained_epoch.val ∧ min_retained_epoch.val ≤ plan.next_epoch.val ∧
              ∀ wk ∈ nk.val, min_retained_epoch.val ≤ wk.epoch.val ∧ wk.epoch.val ≤ plan.next_epoch.val) := by
  refine Triple.mono (Px.droppass_profile4.p4k_batch_remove_and_rekey.ref hm hpr her hp hek) ?_
  rintro b H' ⟨x, hx, ht, F', hr, _⟩
  refine ⟨ht, ?_⟩
  rintro plan fm' nk' rfl
  cases x with
  | Err _ => exact hr.rel.elim
  | Ok v =>
    rcases v with ⟨p0, fm, nk⟩
    obtain ⟨t0, hp0, hpair⟩ := hr.rel
    have hp0_eq : p0 = plan := hp0
    subst hp0_eq
    have hsafe := Members.batch_rekey_master_safety key_epoch manifest_rev min_retained_epoch members pending_removals
      extra_removals pins epoch_keys actor_sub has_promote promote_owner_sub p0 fm nk
      hm_len hpr_len her_len hp_len hek_len hx
    exact ⟨fm, nk, F', ⟨⟨t0, hp0, hpair⟩, hr.dom⟩,
      hsafe.1, hsafe.2.1, hsafe.2.2.1, hsafe.2.2.2.1, hsafe.2.2.2.2.1,
      hsafe.2.2.2.2.2.1, hsafe.2.2.2.2.2.2.1, hsafe.2.2.2.2.2.2.2.1, hsafe.2.2.2.2.2.2.2.2.1⟩

/-- Extracted `Px.droppass_profile4.p4k_batch_remove_and_rekey` LIVENESS:
    Under ANY 1..N departures (including sole Owner, ALL Admins, or departed members with drifted/missing
    pins) leaving ≥ 1 surviving pinned member, there ALWAYS exists a valid succession invocation whose
    extracted execution returns `Sum.inl (plan, fm', nk')` with `plan.rekey_pending = false`,
    `plan.next_epoch = key_epoch + 1`, and ≥ 1 valid `.Owner`! -/
theorem batch_rekey_liveness_program
    {F_m F_pr F_er F_p F_ek : Locs}
    {key_epoch manifest_rev min_retained_epoch : U64}
    {members : Pion.Array KernelMember} {members' : Arr KernelMember}
    {pending_removals : Pion.Array Str} {pending_removals' : Arr Str}
    {empty_extra' : Arr Str}
    {pins : Pion.Array PinnedMemberKey} {pins' : Arr PinnedMemberKey}
    {epoch_keys : Pion.Array KernelEpochKeyRef} {epoch_keys' : Arr KernelEpochKeyRef}
    (hm : H.rep F_m members members')
    (hpr : H.rep F_pr pending_removals pending_removals')
    (her : H.rep F_er (Pion.Array.ofList [] : Pion.Array Str) empty_extra')
    (hp : H.rep F_p pins pins')
    (hek : H.rep F_ek epoch_keys epoch_keys')
    (hke_lt : key_epoch.val + 1 < 2 ^ 64)
    (hmr_lt : manifest_rev.val + 1 < 2 ^ 64)
    (hmin_ge : 1 ≤ min_retained_epoch.val)
    (hmin_le : min_retained_epoch.val ≤ key_epoch.val + 1)
    (hm_len : members.val.length ≤ 2147483647)
    (hpr_len : pending_removals.val.length ≤ 2147483647)
    (hp_len : pins.val.length ≤ 2147483647)
    (hek_len : epoch_keys.val.length ≤ 2147483647)
    (hu : Members.UniqueMemberSubs members.val)
    (hup : Members.UniquePinSubs pins.val)
    (hall_pinned_survivors :
      Members.AllStrictlyPinned pins.val (members.val.filter (fun m => !(pending_removals.val.any (fun s => Rt.eq s m.sub)))))
    (hdeparted : ∃ r ∈ members.val, r.sub ∈ pending_removals.val)
    (hsurvivor : ∃ s ∈ members.val, s.sub ∉ pending_removals.val) :
    ∃ (actor_sub : Str) (has_promote : Bool) (promote_owner_sub : Str),
      Triple Γ (Px.droppass_profile4.p4k_batch_remove_and_rekey key_epoch manifest_rev min_retained_epoch
        members' pending_removals' empty_extra' pins' epoch_keys' actor_sub has_promote promote_owner_sub) H
        fun r H' => Heap.To .none H H' ∧
          ∃ (plan : KernelBatchRekeyPlan) (fm' : Arr KernelMember) (nk' : Arr KernelEpochKeyRef)
            (fm : Pion.Array KernelMember) (nk : Pion.Array KernelEpochKeyRef) (F_out : Locs),
            r = Sum.inl (plan, fm', nk') ∧
            H'.rep F_out (plan, fm, nk) (plan, fm', nk') ∧
            plan.rekey_pending = false ∧
            plan.next_epoch.val = key_epoch.val + 1 ∧
            (∃ o ∈ fm.val, o.role = .Owner) := by
  obtain ⟨actor_sub, has_promote, promote_owner_sub, plan, fm, nk, hok, hrp, hep, how⟩ :=
    Members.batch_rekey_liveness_no_permanent_freeze key_epoch manifest_rev min_retained_epoch members pending_removals pins epoch_keys
      hke_lt hmr_lt hmin_ge hmin_le hm_len hpr_len hp_len hek_len hu hup hall_pinned_survivors hdeparted hsurvivor
  refine ⟨actor_sub, has_promote, promote_owner_sub, ?_⟩
  refine Triple.mono (Px.droppass_profile4.p4k_batch_remove_and_rekey.ref hm hpr her hp hek) ?_
  rintro b H' ⟨x, hx, ht, F', hr, _⟩
  have hxeq : x = .Ok (plan, fm, nk) := Refines.okInj (hx.symm.trans hok)
  subst hxeq
  cases b with
  | inr _ => exact hr.rel.elim
  | inl v =>
    rcases v with ⟨p', fm', nk'⟩
    obtain ⟨t0, hp0, hpair⟩ := hr.rel
    have hp_eq : plan = p' := hp0
    subst hp_eq
    exact ⟨ht, plan, fm', nk', fm, nk, F', rfl, ⟨⟨t0, hp0, hpair⟩, hr.dom⟩, hrp, hep, how⟩

/-- Extracted `Px.droppass_profile4.p4k_verify_self_rotation_transition`:
    a plain `.Member` self-rotation transition succeeds ONLY if `rotation_proof_valid = true`,
    `rotated_sub = actor_sub`, `next_epoch = prev_epoch + 1`, `1 ≤ min_retained_epoch ≤ next_epoch`,
    `OnlySelfKeysChanged` holds (including monotonic actor `key_version` and unchanged peers'
    `key_version`), and `OnlySelfEpochKeysChanged` holds (non-target epoch keys in
    `[min_retained_epoch, prev_epoch]` preserved identically including `boxed_hash`). -/
theorem self_rotation_only_self_keys_changed_program
    {F_p F_n F_pk F_nk : Locs}
    {prev_epoch next_epoch min_retained_epoch : U64}
    {prev_members : Pion.Array KernelMember} {prev_members' : Arr KernelMember}
    {next_members : Pion.Array KernelMember} {next_members' : Arr KernelMember}
    {prev_epoch_keys : Pion.Array KernelEpochKeyRef} {prev_epoch_keys' : Arr KernelEpochKeyRef}
    {next_epoch_keys : Pion.Array KernelEpochKeyRef} {next_epoch_keys' : Arr KernelEpochKeyRef}
    {actor_sub rotated_sub : Str} {rotation_proof_valid : Bool}
    (hp : H.rep F_p prev_members prev_members')
    (hn : H.rep F_n next_members next_members')
    (hpk : H.rep F_pk prev_epoch_keys prev_epoch_keys')
    (hnk : H.rep F_nk next_epoch_keys next_epoch_keys')
    (hp_len : prev_members.val.length ≤ 2147483647)
    (hn_len : next_members.val.length ≤ 2147483647)
    (hpek_len : prev_epoch_keys.val.length ≤ 2147483647)
    (hnek_len : next_epoch_keys.val.length ≤ 2147483647) :
    Triple Γ (Px.droppass_profile4.p4k_verify_self_rotation_transition prev_epoch next_epoch min_retained_epoch
      prev_members' next_members' prev_epoch_keys' next_epoch_keys' actor_sub rotated_sub rotation_proof_valid) H
      fun r H' => Heap.To .none H H' ∧
        (r = Sum.inl () →
          rotation_proof_valid = true ∧
          rotated_sub = actor_sub ∧
          next_epoch.val = prev_epoch.val + 1 ∧
          1 ≤ min_retained_epoch.val ∧ min_retained_epoch.val ≤ next_epoch.val ∧
          Members.OnlySelfKeysChanged prev_members.val next_members.val next_epoch next_epoch_keys.val actor_sub ∧
          Members.OnlySelfEpochKeysChanged prev_epoch next_epoch min_retained_epoch prev_epoch_keys.val next_epoch_keys.val next_members.val actor_sub) := by
  refine Triple.mono (Px.droppass_profile4.p4k_verify_self_rotation_transition.ref hp hn hpk hnk) ?_
  rintro b H' ⟨a, ha, ht, F', hr, _⟩
  refine ⟨ht, ?_⟩
  rintro rfl
  have htr : a = .Ok () := resPlainSame hr.rel
  subst htr
  exact Members.self_rotation_only_self_keys_changed prev_epoch next_epoch min_retained_epoch
    prev_members next_members prev_epoch_keys next_epoch_keys actor_sub rotated_sub rotation_proof_valid
    hp_len hn_len hpek_len hnek_len ha

-- ============================================================================
-- Q2 / Q3 APPROVALS PROGRAM THEOREMS (`Px.droppass_profile4.*`)
-- ============================================================================

/-- Extracted `Px.droppass_profile4.p4k_submit_approval`: expired or future-dated submissions
    are ALWAYS rejected with `Sum.inr .RequestExpired`. -/
theorem approval_submit_rejects_expired_program
    {F_rc F_rg : Locs}
    {req : KernelApprovalRequest} {server_now : U64}
    {rc : Pion.Array Str} {rc' : Arr Str} {rg : Pion.Array Str} {rg' : Arr Str}
    (hrc : H.rep F_rc rc rc') (hrg : H.rep F_rg rg rg')
    (httl : 1 ≤ req.ttl_secs.val ∧ req.ttl_secs.val ≤ 86400)
    (hexp : server_now.val < req.created_at.val ∨ server_now.val - req.created_at.val ≥ req.ttl_secs.val) :
    Triple Γ (Px.droppass_profile4.p4k_submit_approval req server_now rc' rg') H
      fun r H' => Heap.To .none H H' ∧ r = Sum.inr .RequestExpired := by
  have hm := Approvals.approval_submit_rejects_expired_or_future req server_now rc rg httl hexp
  refine Triple.mono (Px.droppass_profile4.p4k_submit_approval.ref hrc hrg) ?_
  rintro b H' ⟨a, ha, ht, F', hr, _⟩
  have heq : a = .Err .RequestExpired := Refines.okInj (ha.symm.trans hm)
  have htr : a = toRes b := resPlainSame hr.rel
  rw [heq] at htr
  cases b with
  | inl _ => cases htr
  | inr e => injection htr with he; exact ⟨ht, congrArg Sum.inr he.symm⟩

/-- Extracted `Px.droppass_profile4.p4k_decide_approval_cas`: ANY terminal state is irreversible (`AlreadyDecided`). -/
theorem approval_terminal_irreversible_program
    {F_rc F_rg : Locs}
    {state : KernelApprovalState} {req : KernelApprovalRequest}
    {decision : ApprovalDecisionP4} {decided_by : Str} {server_now : U64} {approver_sig_valid : Bool}
    {rc : Pion.Array Str} {rc' : Arr Str} {rg : Pion.Array Str} {rg' : Arr Str}
    (hrc : H.rep F_rc rc rc') (hrg : H.rep F_rg rg rg')
    (hterm : state.status ≠ .Pending) :
    Triple Γ (Px.droppass_profile4.p4k_decide_approval_cas state req decision decided_by server_now approver_sig_valid rc' rg') H
      fun r H' => Heap.To .none H H' ∧ r = Sum.inr .AlreadyDecided := by
  have hm := Approvals.approval_terminal_irreversible state req decision decided_by server_now approver_sig_valid rc rg hterm
  refine Triple.mono (Px.droppass_profile4.p4k_decide_approval_cas.ref hrc hrg) ?_
  rintro b H' ⟨a, ha, ht, F', hr, _⟩
  have heq : a = .Err .AlreadyDecided := Refines.okInj (ha.symm.trans hm)
  have htr : a = toRes b := resPlainSame hr.rel
  rw [heq] at htr
  cases b with
  | inl _ => cases htr
  | inr e => injection htr with he; exact ⟨ht, congrArg Sum.inr he.symm⟩

/-- Extracted `Px.droppass_profile4.p4k_decide_approval_cas`: approving ALWAYS enforces
    TTL ∈ [1, 86400], non-expired server clock, memory-only non-disk ephemeral key,
    caller registration, dual-end signatures, and non-revoked caller & plugin grant. -/
theorem approval_approve_security_invariants_program
    {F_rc F_rg : Locs}
    {state : KernelApprovalState} {req : KernelApprovalRequest}
    {decided_by : Str} {server_now : U64} {approver_sig_valid : Bool}
    {rc : Pion.Array Str} {rc' : Arr Str} {rg : Pion.Array Str} {rg' : Arr Str}
    (hrc : H.rep F_rc rc rc') (hrg : H.rep F_rg rg rg')
    (hrc_len : rc.val.length ≤ 2147483647) (hrg_len : rg.val.length ≤ 2147483647) :
    Triple Γ (Px.droppass_profile4.p4k_decide_approval_cas state req .Approved decided_by server_now approver_sig_valid rc' rg') H
      fun r H' => Heap.To .none H H' ∧
        ∀ next, r = Sum.inl next →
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
  refine Triple.mono (Px.droppass_profile4.p4k_decide_approval_cas.ref hrc hrg) ?_
  rintro b H' ⟨a, ha, ht, F', hr, _⟩
  refine ⟨ht, ?_⟩
  rintro next rfl
  have htr : a = .Ok next := resPlainSame hr.rel
  subst htr
  exact Approvals.approval_approve_enforces_all_security_invariants state next req decided_by server_now approver_sig_valid rc rg hrc_len hrg_len ha

-- ============================================================================
-- MIGRATION PROGRAM THEOREMS (`Px.droppass_profile4.*`)
-- ============================================================================

/-- Extracted `Px.droppass_profile4.p4k_encode_tagged_id_preimage` is strictly injective
    across all 3 legacy vault classes (`Personal` / `Workspace` / `Shared`) and `(ws, vault, item)`. -/
theorem migration_id_preimage_injective_program
    {F_w1 F_v1 F_i1 F_w2 F_v2 F_i2 : Locs}
    {k1 k2 : LegacyVaultKindP4}
    {ws1 ws2 v1 v2 i1 i2 : Pion.Array I32}
    {ws1' ws2' v1' v2' i1' i2' : Arr I32}
    (hw1 : H.rep F_w1 ws1 ws1') (hv1 : H.rep F_v1 v1 v1') (hi1 : H.rep F_i1 i1 i1')
    (hw2 : H.rep F_w2 ws2 ws2') (hv2 : H.rep F_v2 v2 v2') (hi2 : H.rep F_i2 i2 i2')
    (hw1l : ws1.val.length ≤ 2147483647) (hv1l : v1.val.length ≤ 2147483647) (hi1l : i1.val.length ≤ 2147483647)
    (hw2l : ws2.val.length ≤ 2147483647) (hv2l : v2.val.length ≤ 2147483647) (hi2l : i2.val.length ≤ 2147483647) :
    Triple Γ (Px.droppass_profile4.p4k_encode_tagged_id_preimage k1 ws1' v1' i1') H
      fun out1' H1 =>
        ∃ (out1 : Pion.Array I32) (F_o1 : Locs), H1.rep F_o1 out1 out1' ∧
          Triple Γ (Px.droppass_profile4.p4k_encode_tagged_id_preimage k2 ws2' v2' i2') H
            fun out2' H2 =>
              ∃ (out2 : Pion.Array I32) (F_o2 : Locs), H2.rep F_o2 out2 out2' ∧
                (out1 = out2 → k1 = k2 ∧ ws1 = ws2 ∧ v1 = v2 ∧ i1 = i2) := by
  refine Triple.mono (Px.droppass_profile4.p4k_encode_tagged_id_preimage.ref hw1 hv1 hi1) ?_
  rintro out1' H1 ⟨out1, h1, _, F1, hr1, _⟩
  refine ⟨out1, F1, hr1, ?_⟩
  refine Triple.mono (Px.droppass_profile4.p4k_encode_tagged_id_preimage.ref hw2 hv2 hi2) ?_
  rintro out2' H2 ⟨out2, h2, _, F2, hr2, _⟩
  refine ⟨out2, F2, hr2, ?_⟩
  intro heq; subst heq
  exact Migration.encode_tagged_id_preimage_injective k1 k2 ws1 ws2 v1 v2 i1 i2 out1
    hw1l hv1l hi1l hw2l hv2l hi2l h1 h2

/-- Extracted `Px.droppass_profile4.p4k_migrate_members` preserves member subset,
    order-preserving non-escalating roles, deduplication, and ≥ 1 Owner. -/
theorem migration_members_subset_program
    {F_l F_s : Locs}
    {kind : LegacyVaultKindP4}
    {legacy_members : Pion.Array LegacyMemberP4} {legacy_members' : Arr LegacyMemberP4}
    {selected_subs : Pion.Array Str} {selected_subs' : Arr Str}
    (hl : H.rep F_l legacy_members legacy_members') (hs : H.rep F_s selected_subs selected_subs')
    (hl_len : legacy_members.val.length ≤ 2147483647) (hs_len : selected_subs.val.length ≤ 2147483647) :
    Triple Γ (Px.droppass_profile4.p4k_migrate_members kind legacy_members' selected_subs') H
      fun r H' => Heap.To .none H H' ∧
        ∀ out', r = Sum.inl out' →
          ∃ (out : Pion.Array MigratedMemberP4) (F_out : Locs), H'.rep F_out out out' ∧
            (∀ m' ∈ out.val, ∃ m ∈ legacy_members.val,
              m'.sub = m.sub ∧ m'.role = Migration.mapLegacyRoleVal m.legacy_role ∧ m.sub ∈ selected_subs.val) ∧
            (∃ o ∈ out.val, o.role = .Owner) ∧
            out.val.Pairwise (fun a b => a.sub ≠ b.sub) := by
  refine Triple.mono (Px.droppass_profile4.p4k_migrate_members.ref hl hs) ?_
  rintro b H' ⟨x, hx, ht, F', hr, _⟩
  refine ⟨ht, ?_⟩
  rintro out' rfl
  cases x with
  | Err _ => exact hr.rel.elim
  | Ok out =>
    have hspec := Migration.migrate_members_subset_no_escalation_and_has_owner kind legacy_members selected_subs out hl_len hs_len hx
    exact ⟨out, F', ⟨hr.rel, hr.dom⟩, hspec.1, hspec.2.1, hspec.2.2.1⟩

end DropPassProofs.Program
