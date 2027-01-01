import PionLean.Refine
import Models.MembersApprovals
import Px.DroppassProfile4
/-!
Refinement proofs connecting the ACTUAL `pionc extract-lean` output
(`Px.droppass_profile4.*`) to the pure Aeneas/PionLean model
(`Models.MembersApprovals`).
Every single extracted function is proved to refine its pure model with `prefine`.
-/
open PionLean.Sem
open Aeneas.Std hiding Str

set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

-- All Pt.droppass_profile4 kernel types contain no heap addresses and are `Plain`.
instance : Plain Str := {}
instance : Plain Pt.droppass_profile4.Profile4Error := {}
instance : Plain Pt.droppass_profile4.MemberRole := {}
instance : Plain Pt.droppass_profile4.PinnedMemberKey := {}
instance : Plain Pt.droppass_profile4.KernelMember := {}
instance : Plain Pt.droppass_profile4.KernelEpochKeyRef := {}
instance : Plain Pt.droppass_profile4.KernelBatchRekeyPlan := {}
instance : Plain Pt.droppass_profile4.ApprovalDecisionP4 := {}
instance : Plain Pt.droppass_profile4.KernelApprovalStatus := {}
instance : Plain Pt.droppass_profile4.KernelApprovalRequest := {}
instance : Plain Pt.droppass_profile4.KernelApprovalState := {}
instance : Plain Pt.droppass_profile4.LegacyVaultKindP4 := {}
instance : Plain Pt.droppass_profile4.LegacyRoleP4 := {}
instance : Plain Pt.droppass_profile4.LegacyMemberP4 := {}
instance : Plain Pt.droppass_profile4.MigratedMemberP4 := {}
instance : Plain Pt.droppass_profile4.MigratedRecordState := {}
instance : Plain Pt.droppass_profile4.MigrationStepP4 := {}
instance : Plain Pt.droppass_profile4.MigrationStateP4 := {}

namespace MembersApprovalsRef
variable {Γ : Ctx}

theorem _root_.Px.droppass_profile4.P4K_APPROVAL_MAX_TTL_SECS.ref {H : Heap} :
    Refines Γ H (_root_.droppass_profile4.P4K_APPROVAL_MAX_TTL_SECS)
      (Px.droppass_profile4.P4K_APPROVAL_MAX_TTL_SECS) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.P4K_APPROVAL_MAX_TTL_SECS Px.droppass_profile4.P4K_APPROVAL_MAX_TTL_SECS
  prefine

theorem _root_.Px.droppass_profile4.p4k_approval_is_expired.ref {H : Heap} {created_at ttl_secs server_now : U64} :
    Refines Γ H (_root_.droppass_profile4.p4k_approval_is_expired created_at ttl_secs server_now)
      (Px.droppass_profile4.p4k_approval_is_expired created_at ttl_secs server_now) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_approval_is_expired Px.droppass_profile4.p4k_approval_is_expired
  prefine

theorem _root_.Px.droppass_profile4.p4k_str_in_list.ref {H : Heap} {F_xs : Locs}
    {xs : Pion.Array Str} {xs' : Arr Str} {target : Str} (h_xs : H.rep F_xs xs xs') :
    Refines Γ H (_root_.droppass_profile4.p4k_str_in_list xs target)
      (Px.droppass_profile4.p4k_str_in_list xs' target) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_str_in_list Px.droppass_profile4.p4k_str_in_list
  prefine

theorem _root_.Px.droppass_profile4.p4k_is_terminal_approval_status.ref {H : Heap}
    {status : Pt.droppass_profile4.KernelApprovalStatus} :
    Refines Γ H (_root_.droppass_profile4.p4k_is_terminal_approval_status status)
      (Px.droppass_profile4.p4k_is_terminal_approval_status status) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_is_terminal_approval_status Px.droppass_profile4.p4k_is_terminal_approval_status
  prefine

theorem _root_.Px.droppass_profile4.p4k_find_member_index.ref {H : Heap} {F_m : Locs}
    {members : Pion.Array Pt.droppass_profile4.KernelMember} {members' : Arr Pt.droppass_profile4.KernelMember}
    {sub : Str} (h_m : H.rep F_m members members') :
    Refines Γ H (_root_.droppass_profile4.p4k_find_member_index members sub)
      (Px.droppass_profile4.p4k_find_member_index members' sub) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_find_member_index Px.droppass_profile4.p4k_find_member_index
  prefine

theorem _root_.Px.droppass_profile4.p4k_find_pin_index.ref {H : Heap} {F_p : Locs}
    {pins : Pion.Array Pt.droppass_profile4.PinnedMemberKey} {pins' : Arr Pt.droppass_profile4.PinnedMemberKey}
    {sub : Str} (h_p : H.rep F_p pins pins') :
    Refines Γ H (_root_.droppass_profile4.p4k_find_pin_index pins sub)
      (Px.droppass_profile4.p4k_find_pin_index pins' sub) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_find_pin_index Px.droppass_profile4.p4k_find_pin_index
  prefine

theorem _root_.Px.droppass_profile4.p4k_pin_matches.ref {H : Heap}
    {pin : Pt.droppass_profile4.PinnedMemberKey} {enc_hash sign_hash rec_hash : Str} {key_version : U64} :
    Refines Γ H (_root_.droppass_profile4.p4k_pin_matches pin enc_hash sign_hash rec_hash key_version)
      (Px.droppass_profile4.p4k_pin_matches pin enc_hash sign_hash rec_hash key_version) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_pin_matches Px.droppass_profile4.p4k_pin_matches
  prefine

theorem _root_.Px.droppass_profile4.p4k_find_epoch_key_exact.ref {H : Heap} {F_k : Locs}
    {keys : Pion.Array Pt.droppass_profile4.KernelEpochKeyRef} {keys' : Arr Pt.droppass_profile4.KernelEpochKeyRef}
    {sub : Str} {epoch : U64} {boxed_hash : Str} (h_k : H.rep F_k keys keys') :
    Refines Γ H (_root_.droppass_profile4.p4k_find_epoch_key_exact keys sub epoch boxed_hash)
      (Px.droppass_profile4.p4k_find_epoch_key_exact keys' sub epoch boxed_hash) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_find_epoch_key_exact Px.droppass_profile4.p4k_find_epoch_key_exact
  prefine

theorem _root_.Px.droppass_profile4.p4k_has_epoch_key_for_sub_epoch.ref {H : Heap} {F_k : Locs}
    {keys : Pion.Array Pt.droppass_profile4.KernelEpochKeyRef} {keys' : Arr Pt.droppass_profile4.KernelEpochKeyRef}
    {sub : Str} {epoch : U64} (h_k : H.rep F_k keys keys') :
    Refines Γ H (_root_.droppass_profile4.p4k_has_epoch_key_for_sub_epoch keys sub epoch)
      (Px.droppass_profile4.p4k_has_epoch_key_for_sub_epoch keys' sub epoch) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_has_epoch_key_for_sub_epoch Px.droppass_profile4.p4k_has_epoch_key_for_sub_epoch
  prefine

theorem _root_.Px.droppass_profile4.p4k_count_owners.ref {H : Heap} {F_m : Locs}
    {members : Pion.Array Pt.droppass_profile4.KernelMember} {members' : Arr Pt.droppass_profile4.KernelMember}
    (h_m : H.rep F_m members members') :
    Refines Γ H (_root_.droppass_profile4.p4k_count_owners members)
      (Px.droppass_profile4.p4k_count_owners members') (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_count_owners Px.droppass_profile4.p4k_count_owners
  prefine

theorem _root_.Px.droppass_profile4.p4k_legacy_vault_kind_tag.ref {H : Heap}
    {kind : Pt.droppass_profile4.LegacyVaultKindP4} :
    Refines Γ H (_root_.droppass_profile4.p4k_legacy_vault_kind_tag kind)
      (Px.droppass_profile4.p4k_legacy_vault_kind_tag kind) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_legacy_vault_kind_tag Px.droppass_profile4.p4k_legacy_vault_kind_tag
  prefine

theorem _root_.Px.droppass_profile4.p4k_merge_migrated_record.ref {H : Heap}
    {has_existing : Bool} {cur incoming : Pt.droppass_profile4.MigratedRecordState} {incoming_id_valid : Bool} :
    Refines Γ H (_root_.droppass_profile4.p4k_merge_migrated_record has_existing cur incoming incoming_id_valid)
      (Px.droppass_profile4.p4k_merge_migrated_record has_existing cur incoming incoming_id_valid) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_merge_migrated_record Px.droppass_profile4.p4k_merge_migrated_record
  prefine

theorem _root_.Px.droppass_profile4.migration_step_index.ref {H : Heap}
    {step : Pt.droppass_profile4.MigrationStepP4} :
    Refines Γ H (_root_.droppass_profile4.migration_step_index step)
      (Px.droppass_profile4.migration_step_index step) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.migration_step_index Px.droppass_profile4.migration_step_index
  prefine

theorem _root_.Px.droppass_profile4.p4_advance_migration.ref {H : Heap}
    {state : Pt.droppass_profile4.MigrationStateP4} {target : Pt.droppass_profile4.MigrationStepP4} :
    Refines Γ H (_root_.droppass_profile4.p4_advance_migration state target)
      (Px.droppass_profile4.p4_advance_migration state target) (Ok .none .none H) := by
  cases h1 : state.step <;> cases h2 : target <;>
    (unfold _root_.droppass_profile4.p4_advance_migration Px.droppass_profile4.p4_advance_migration;
     simp only [h1, h2]; prefine)

theorem _root_.Px.droppass_profile4.p4k_legacy_role_rank.ref {H : Heap}
    {r : Pt.droppass_profile4.LegacyRoleP4} :
    Refines Γ H (_root_.droppass_profile4.p4k_legacy_role_rank r)
      (Px.droppass_profile4.p4k_legacy_role_rank r) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_legacy_role_rank Px.droppass_profile4.p4k_legacy_role_rank
  prefine

theorem _root_.Px.droppass_profile4.p4k_member_role_rank.ref {H : Heap}
    {r : Pt.droppass_profile4.MemberRole} :
    Refines Γ H (_root_.droppass_profile4.p4k_member_role_rank r)
      (Px.droppass_profile4.p4k_member_role_rank r) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_member_role_rank Px.droppass_profile4.p4k_member_role_rank
  prefine

theorem _root_.Px.droppass_profile4.p4k_map_legacy_role.ref {H : Heap}
    {r : Pt.droppass_profile4.LegacyRoleP4} :
    Refines Γ H (_root_.droppass_profile4.p4k_map_legacy_role r)
      (Px.droppass_profile4.p4k_map_legacy_role r) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_map_legacy_role Px.droppass_profile4.p4k_map_legacy_role
  prefine

theorem _root_.Px.droppass_profile4.p4k_migrated_member_exists.ref {H : Heap} {F_m : Locs}
    {members : Pion.Array Pt.droppass_profile4.MigratedMemberP4}
    {members' : Arr Pt.droppass_profile4.MigratedMemberP4} {sub : Str}
    (h_m : H.rep F_m members members') :
    Refines Γ H (_root_.droppass_profile4.p4k_migrated_member_exists members sub)
      (Px.droppass_profile4.p4k_migrated_member_exists members' sub) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_migrated_member_exists Px.droppass_profile4.p4k_migrated_member_exists
  prefine

theorem _root_.Px.droppass_profile4.p4k_approval_ttl_valid.ref {H : Heap} {ttl_secs : U64} :
    Refines Γ H (_root_.droppass_profile4.p4k_approval_ttl_valid ttl_secs)
      (Px.droppass_profile4.p4k_approval_ttl_valid ttl_secs) (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_approval_ttl_valid Px.droppass_profile4.p4k_approval_ttl_valid
  prefine

theorem _root_.Px.droppass_profile4.p4k_verify_key_against_pins_and_members.ref {H : Heap} {F_m F_p : Locs}
    {members : Pion.Array Pt.droppass_profile4.KernelMember} {members' : Arr Pt.droppass_profile4.KernelMember}
    {pins : Pion.Array Pt.droppass_profile4.PinnedMemberKey} {pins' : Arr Pt.droppass_profile4.PinnedMemberKey}
    {sub enc_hash sign_hash rec_hash : Str} {key_version : U64} {recovery_endorsed : Bool}
    (h_m : H.rep F_m members members') (h_p : H.rep F_p pins pins') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_verify_key_against_pins_and_members members pins sub enc_hash sign_hash rec_hash key_version recovery_endorsed)
      (Px.droppass_profile4.p4k_verify_key_against_pins_and_members members' pins' sub enc_hash sign_hash rec_hash key_version recovery_endorsed)
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_verify_key_against_pins_and_members
    _root_.droppass_profile4.p4k_verify_key_pin_tail
    Px.droppass_profile4.p4k_verify_key_against_pins_and_members
  prefine

theorem _root_.Px.droppass_profile4.p4k_all_members_strictly_pinned.ref {H : Heap} {F_p F_m : Locs}
    {pins : Pion.Array Pt.droppass_profile4.PinnedMemberKey} {pins' : Arr Pt.droppass_profile4.PinnedMemberKey}
    {members : Pion.Array Pt.droppass_profile4.KernelMember} {members' : Arr Pt.droppass_profile4.KernelMember}
    (h_p : H.rep F_p pins pins') (h_m : H.rep F_m members members') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_all_members_strictly_pinned pins members)
      (Px.droppass_profile4.p4k_all_members_strictly_pinned pins' members')
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_all_members_strictly_pinned Px.droppass_profile4.p4k_all_members_strictly_pinned
  prefine

theorem _root_.Px.droppass_profile4.p4k_all_subs_in_members.ref {H : Heap} {F_n F_h : Locs}
    {needles : Pion.Array Pt.droppass_profile4.KernelMember} {needles' : Arr Pt.droppass_profile4.KernelMember}
    {haystack : Pion.Array Pt.droppass_profile4.KernelMember} {haystack' : Arr Pt.droppass_profile4.KernelMember}
    (h_n : H.rep F_n needles needles') (h_h : H.rep F_h haystack haystack') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_all_subs_in_members needles haystack)
      (Px.droppass_profile4.p4k_all_subs_in_members needles' haystack')
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_all_subs_in_members Px.droppass_profile4.p4k_all_subs_in_members
  prefine

theorem _root_.Px.droppass_profile4.p4k_verify_self_rotation_transition.ref {H : Heap} {F_p F_n F_pk F_nk : Locs}
    {prev_epoch next_epoch min_retained_epoch : U64}
    {prev_members : Pion.Array Pt.droppass_profile4.KernelMember} {prev_members' : Arr Pt.droppass_profile4.KernelMember}
    {next_members : Pion.Array Pt.droppass_profile4.KernelMember} {next_members' : Arr Pt.droppass_profile4.KernelMember}
    {prev_epoch_keys : Pion.Array Pt.droppass_profile4.KernelEpochKeyRef} {prev_epoch_keys' : Arr Pt.droppass_profile4.KernelEpochKeyRef}
    {next_epoch_keys : Pion.Array Pt.droppass_profile4.KernelEpochKeyRef} {next_epoch_keys' : Arr Pt.droppass_profile4.KernelEpochKeyRef}
    {actor_sub rotated_sub : Str} {rotation_proof_valid : Bool}
    (h_p : H.rep F_p prev_members prev_members') (h_n : H.rep F_n next_members next_members')
    (h_pk : H.rep F_pk prev_epoch_keys prev_epoch_keys') (h_nk : H.rep F_nk next_epoch_keys next_epoch_keys') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_verify_self_rotation_transition prev_epoch next_epoch min_retained_epoch prev_members next_members prev_epoch_keys next_epoch_keys actor_sub rotated_sub rotation_proof_valid)
      (Px.droppass_profile4.p4k_verify_self_rotation_transition prev_epoch next_epoch min_retained_epoch prev_members' next_members' prev_epoch_keys' next_epoch_keys' actor_sub rotated_sub rotation_proof_valid)
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_verify_self_rotation_transition Px.droppass_profile4.p4k_verify_self_rotation_transition
  prefine

theorem _root_.Px.droppass_profile4.p4k_change_member_role.ref {H : Heap} {F_m : Locs}
    {members : Pion.Array Pt.droppass_profile4.KernelMember} {members' : Arr Pt.droppass_profile4.KernelMember}
    {actor_sub target_sub : Str} {new_role : Pt.droppass_profile4.MemberRole}
    (h_m : H.rep F_m members members') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_change_member_role members actor_sub target_sub new_role)
      (Px.droppass_profile4.p4k_change_member_role members' actor_sub target_sub new_role)
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_change_member_role Px.droppass_profile4.p4k_change_member_role
  prefine

theorem _root_.Px.droppass_profile4.p4k_mark_member_departed.ref {H : Heap} {F_m F_pr F_p : Locs}
    {members : Pion.Array Pt.droppass_profile4.KernelMember} {members' : Arr Pt.droppass_profile4.KernelMember}
    {pending_removals : Pion.Array Str} {pending_removals' : Arr Str}
    {pins : Pion.Array Pt.droppass_profile4.PinnedMemberKey} {pins' : Arr Pt.droppass_profile4.PinnedMemberKey}
    {rekey_pending : Bool} {departed_sub : Str}
    (h_m : H.rep F_m members members') (h_pr : H.rep F_pr pending_removals pending_removals')
    (h_p : H.rep F_p pins pins') (hd_pr_p : F_pr.Disj F_p) :
    Refines Γ H
      (_root_.droppass_profile4.p4k_mark_member_departed members pending_removals pins rekey_pending departed_sub)
      (Px.droppass_profile4.p4k_mark_member_departed members' pending_removals' pins' rekey_pending departed_sub)
      (Ok .none (F_pr.or F_p) H) := by
  unfold _root_.droppass_profile4.p4k_mark_member_departed Px.droppass_profile4.p4k_mark_member_departed
  prefine

theorem _root_.Px.droppass_profile4.p4k_encode_tagged_id_preimage.ref {H : Heap} {F_w F_v F_i : Locs}
    {kind : Pt.droppass_profile4.LegacyVaultKindP4}
    {ws : Pion.Array I32} {ws' : Arr I32}
    {vault : Pion.Array I32} {vault' : Arr I32}
    {item : Pion.Array I32} {item' : Arr I32}
    (h_w : H.rep F_w ws ws') (h_v : H.rep F_v vault vault') (h_i : H.rep F_i item item') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_encode_tagged_id_preimage kind ws vault item)
      (Px.droppass_profile4.p4k_encode_tagged_id_preimage kind ws' vault' item')
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_encode_tagged_id_preimage
    _root_.droppass_profile4.p4k_push_i32_loop
    Px.droppass_profile4.p4k_encode_tagged_id_preimage
  prefine

theorem _root_.Px.droppass_profile4.p4k_migrate_members.ref {H : Heap} {F_l F_s : Locs}
    {kind : Pt.droppass_profile4.LegacyVaultKindP4}
    {legacy_members : Pion.Array Pt.droppass_profile4.LegacyMemberP4}
    {legacy_members' : Arr Pt.droppass_profile4.LegacyMemberP4}
    {selected_subs : Pion.Array Str} {selected_subs' : Arr Str}
    (h_l : H.rep F_l legacy_members legacy_members') (h_s : H.rep F_s selected_subs selected_subs') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_migrate_members kind legacy_members selected_subs)
      (Px.droppass_profile4.p4k_migrate_members kind legacy_members' selected_subs')
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_migrate_members
    _root_.droppass_profile4.p4k_migrate_members_tail
    Px.droppass_profile4.p4k_migrate_members
  prefine

theorem _root_.Px.droppass_profile4.p4k_submit_approval.ref {H : Heap} {F_rc F_rg : Locs}
    {req : Pt.droppass_profile4.KernelApprovalRequest} {server_now : U64}
    {revoked_callers : Pion.Array Str} {revoked_callers' : Arr Str}
    {revoked_grants : Pion.Array Str} {revoked_grants' : Arr Str}
    (h_rc : H.rep F_rc revoked_callers revoked_callers')
    (h_rg : H.rep F_rg revoked_grants revoked_grants') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_submit_approval req server_now revoked_callers revoked_grants)
      (Px.droppass_profile4.p4k_submit_approval req server_now revoked_callers' revoked_grants')
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_submit_approval Px.droppass_profile4.p4k_submit_approval
  prefine

theorem _root_.Px.droppass_profile4.p4k_decide_approval_cas.ref {H : Heap} {F_rc F_rg : Locs}
    {state : Pt.droppass_profile4.KernelApprovalState}
    {req : Pt.droppass_profile4.KernelApprovalRequest}
    {decision : Pt.droppass_profile4.ApprovalDecisionP4}
    {decided_by : Str} {server_now : U64} {approver_sig_valid : Bool}
    {revoked_callers : Pion.Array Str} {revoked_callers' : Arr Str}
    {revoked_grants : Pion.Array Str} {revoked_grants' : Arr Str}
    (h_rc : H.rep F_rc revoked_callers revoked_callers')
    (h_rg : H.rep F_rg revoked_grants revoked_grants') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_decide_approval_cas state req decision decided_by server_now approver_sig_valid revoked_callers revoked_grants)
      (Px.droppass_profile4.p4k_decide_approval_cas state req decision decided_by server_now approver_sig_valid revoked_callers' revoked_grants')
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_decide_approval_cas Px.droppass_profile4.p4k_decide_approval_cas
  prefine

theorem _root_.Px.droppass_profile4.p4k_batch_remove_and_rekey.ref {H : Heap}
    {F_m F_pr F_er F_p F_ek : Locs}
    {key_epoch manifest_rev min_retained_epoch : U64}
    {members : Pion.Array Pt.droppass_profile4.KernelMember} {members' : Arr Pt.droppass_profile4.KernelMember}
    {pending_removals : Pion.Array Str} {pending_removals' : Arr Str}
    {extra_removals : Pion.Array Str} {extra_removals' : Arr Str}
    {pins : Pion.Array Pt.droppass_profile4.PinnedMemberKey} {pins' : Arr Pt.droppass_profile4.PinnedMemberKey}
    {epoch_keys : Pion.Array Pt.droppass_profile4.KernelEpochKeyRef} {epoch_keys' : Arr Pt.droppass_profile4.KernelEpochKeyRef}
    {actor_sub : Str} {has_promote : Bool} {promote_owner_sub : Str}
    (h_m : H.rep F_m members members')
    (h_pr : H.rep F_pr pending_removals pending_removals')
    (h_er : H.rep F_er extra_removals extra_removals')
    (h_p : H.rep F_p pins pins')
    (h_ek : H.rep F_ek epoch_keys epoch_keys') :
    Refines Γ H
      (_root_.droppass_profile4.p4k_batch_remove_and_rekey key_epoch manifest_rev min_retained_epoch members pending_removals extra_removals pins epoch_keys actor_sub has_promote promote_owner_sub)
      (Px.droppass_profile4.p4k_batch_remove_and_rekey key_epoch manifest_rev min_retained_epoch members' pending_removals' extra_removals' pins' epoch_keys' actor_sub has_promote promote_owner_sub)
      (Ok .none .none H) := by
  unfold _root_.droppass_profile4.p4k_batch_remove_and_rekey Px.droppass_profile4.p4k_batch_remove_and_rekey
  prefine

end MembersApprovalsRef
