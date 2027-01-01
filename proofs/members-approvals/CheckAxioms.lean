/-
Axiom gate for DropPass Profile 4 Lean 4 formal verification (Q1 Members,
Q2/Q3 Approvals, Migration): every theorem MUST depend ONLY on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) — 0 `sorry`, 0 custom `axiom`.
-/
import DropPassProofs.MembersApprovalsRefine
import DropPassProofs.MembersProofs
import DropPassProofs.ApprovalsProofs
import DropPassProofs.MigrationProofs
import DropPassProofs.MembersApprovalsProgram

-- Q1: Members, Public-Key Pinning, Atomic Batch Removal & Liveness (Model Theorems)
#print axioms DropPassProofs.Members.verify_key_zero_version_rejected
#print axioms DropPassProofs.Members.verify_key_active_member_rollback_rejected
#print axioms DropPassProofs.Members.verify_key_active_member_mismatch
#print axioms DropPassProofs.Members.verify_key_historical_pin_rollback_rejected
#print axioms DropPassProofs.Members.verify_key_historical_pin_mismatch
#print axioms DropPassProofs.Members.all_members_strictly_pinned_sound
#print axioms DropPassProofs.Members.all_members_strictly_pinned_complete
#print axioms DropPassProofs.Members.change_role_member_always_unauthorized
#print axioms DropPassProofs.Members.change_role_admin_cannot_touch_owner
#print axioms DropPassProofs.Members.change_role_never_zero_owners
#print axioms DropPassProofs.Members.batch_rekey_master_safety
#print axioms DropPassProofs.Members.batch_rekey_liveness_no_permanent_freeze
#print axioms DropPassProofs.Members.self_rotation_only_self_keys_changed

-- Q2/Q3: Plugin Standing Grants & Dual-End Single-Commit-Point Approvals (Model Theorems)
#print axioms DropPassProofs.Approvals.approval_ttl_valid_iff
#print axioms DropPassProofs.Approvals.approval_is_expired_iff
#print axioms DropPassProofs.Approvals.approval_terminal_irreversible
#print axioms DropPassProofs.Approvals.approval_decide_ok_is_terminal
#print axioms DropPassProofs.Approvals.approval_dual_end_cas_single_winner
#print axioms DropPassProofs.Approvals.approval_submit_rejects_bad_ttl
#print axioms DropPassProofs.Approvals.approval_submit_rejects_expired_or_future
#print axioms DropPassProofs.Approvals.approval_decide_rejects_bad_ttl
#print axioms DropPassProofs.Approvals.approval_expired_cannot_be_approved
#print axioms DropPassProofs.Approvals.approval_submit_requires_memory_ephemeral_and_auth
#print axioms DropPassProofs.Approvals.approval_approve_enforces_all_security_invariants
#print axioms DropPassProofs.Approvals.approval_revoked_caller_always_rejected_submit
#print axioms DropPassProofs.Approvals.approval_revoked_grant_always_rejected_submit
#print axioms DropPassProofs.Approvals.approval_revoked_caller_always_rejected_approve
#print axioms DropPassProofs.Approvals.approval_revoked_grant_always_rejected_approve

-- Lossless Migration: 3-Class Injective ID Framing, Role Monotonicity, Tombstone Merge & Step Machine
#print axioms DropPassProofs.Migration.legacy_vault_kind_tag_injective
#print axioms DropPassProofs.Migration.encode_tagged_id_preimage_injective
#print axioms DropPassProofs.Migration.legacy_role_map_monotone
#print axioms DropPassProofs.Migration.legacy_role_map_no_escalation
#print axioms DropPassProofs.Migration.migrate_members_subset_no_escalation_and_has_owner
#print axioms DropPassProofs.Migration.merge_migrated_record_no_resurrection
#print axioms DropPassProofs.Migration.advance_migration_strict_order_and_parity_gate

-- End-to-End Extracted Program Theorems (`Px.droppass_profile4.*`)
#print axioms DropPassProofs.Program.verify_key_active_member_mismatch_program
#print axioms DropPassProofs.Program.verify_key_active_member_rollback_program
#print axioms DropPassProofs.Program.verify_key_historical_pin_mismatch_program
#print axioms DropPassProofs.Program.change_role_member_unauthorized_program
#print axioms DropPassProofs.Program.change_role_admin_cannot_touch_owner_program
#print axioms DropPassProofs.Program.batch_rekey_master_safety_program
#print axioms DropPassProofs.Program.batch_rekey_liveness_program
#print axioms DropPassProofs.Program.self_rotation_only_self_keys_changed_program
#print axioms DropPassProofs.Program.approval_submit_rejects_expired_program
#print axioms DropPassProofs.Program.approval_terminal_irreversible_program
#print axioms DropPassProofs.Program.approval_approve_security_invariants_program
#print axioms DropPassProofs.Program.migration_id_preimage_injective_program
#print axioms DropPassProofs.Program.migration_members_subset_program
