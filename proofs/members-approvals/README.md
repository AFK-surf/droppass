# Profile 4 members, approvals, and migration proofs

Run these checks from the DropPass root with Git, Python 3, elan,
a clean checkout of [Pion 0.4.2](https://github.com/AFK-surf/pion/tree/052cf6d59dfa2d7e75afd29a7776168c477fe9b7),
and the corresponding `pionc` binary. Keep the application CI compiler pin separate.

```sh
export PION_SRC=/absolute/path/to/pion
export PIONC=/absolute/path/to/pionc
./proofs/members-approvals/verify.sh
```

The script checks `pionc`, Aeneas (`2e3d4488280bb8a95411db81019a7854a784861f`),
and `PION_SRC` (`052cf6d59dfa2d7e75afd29a7776168c477fe9b7`). It restores
`PionLean/` from `PION_SRC/lean/PionLean` (or a sparse clone when `PION_SRC`
is unset), runs `pionc test packages/profile4 --json`, extracts the 30 pure
kernel items into `Pt/` and `Px/` via `pionc extract-lean --only`, checks for
forbidden proof terms (`sorry`, `admit`, `sorryAx`, `bv_decide`,
`native_decide`, `unsafe`, and custom `axiom` declarations including indented
forms), builds `Pt`, `Px`, `Models`, and `DropPassProofs`, and enforces a
strict `#print axioms` allowlist (`propext`, `Classical.choice`, `Quot.sound`)
on all 48 theorems listed in [CheckAxioms.lean](CheckAxioms.lean).
`PionLean/`, `Pt/`, `Px/`, `.lake/`, and `.deps/` are ignored by Git.

## What is checked

| Kernel area | Extracted items / proofs |
| --- | --- |
| Membership, pinning, role guards, and batch rekey | [MembersProofs.lean](DropPassProofs/MembersProofs.lean) and [MembersApprovalsProgram.lean](DropPassProofs/MembersApprovalsProgram.lean) verify zero `key_version` rejection, monotonic `key_version` rollback rejection (active member and historical pin), pin mismatch rejection, strict pinning soundness/completeness, role change guards, `p4k_verify_self_rotation_transition` (member fields, roles, `key_version`, and `epoch_keys` preservation within `[min_retained_epoch, prev_epoch]`), batch rekey safety (`batch_rekey_master_safety_program` proves epoch/rev bump, `rekey_pending = false`, ≥ 1 Owner, exclusion of removed/unpinned members, current-epoch coverage, survivor historical key retention within `[min_retained_epoch, key_epoch]`, and output epoch bounds; Member/Admin guards for `extra_removals` are proved in the model theorem `Members.batch_rekey_master_safety`), and succession liveness under `pending_removals` when surviving members are pinned. |
| Approvals and standing plugin grants | [ApprovalsProofs.lean](DropPassProofs/ApprovalsProofs.lean) and [MembersApprovalsProgram.lean](DropPassProofs/MembersApprovalsProgram.lean) verify `1 <= ttl_secs <= 86400`, overflow-safe expiry, submission clock-window rejection (expired or future `created_at`), terminal-state irreversibility (`p4k_decide_approval_cas`), memory-only non-disk ephemeral key checks, and revocation/boolean gating inside `p4k_submit_approval` and `p4k_decide_approval_cas`. |
| Lossless migration | [MigrationProofs.lean](DropPassProofs/MigrationProofs.lean) verifies injectivity of `p4k_legacy_vault_kind_tag` and `p4k_encode_tagged_id_preimage`, role rank monotonicity / no escalation, subset preservation with Owner presence, tombstone-dominating merge (`p4k_merge_migrated_record`), and strict 7-step transition order (`p4_advance_migration`). |
| Refinement (`prefine`) | [MembersApprovalsRefine.lean](DropPassProofs/MembersApprovalsRefine.lean) links the 30 extracted `Px.droppass_profile4.*` definitions to the pure Lean models in [MembersApprovals.lean](Models/MembersApprovals.lean). |

## Boundaries

These are proofs of pure decision kernels with explicit boolean/hash inputs.
They do **not** prove wrapper argument wiring, cryptographic primitives,
transport/storage CAS behavior, or the Pion-to-Lean extractor / `PionLean`
semantics. Key boundaries outside the extracted proofs:

* **Non-kernel manifest checks**: `p4_verify_manifest_transition` enforces
  role-change, removal, co-owner protection, endorsed-rejoin, and succession
  checks outside the extracted pure kernel. `p4k_verify_self_rotation_transition`
  covers self-rotation member fields, `key_version`, and `epoch_keys`
  preservation.
* **Uncalled extracted items**: 8 of the 30 extracted items have no direct
  non-kernel production caller in `packages/profile4/src/`
  (`p4k_mark_member_departed`, `p4k_migrate_members`, `p4k_map_legacy_role`,
  `p4k_migrated_member_exists`, `p4k_legacy_role_rank`, `p4k_member_role_rank`,
  `p4k_is_terminal_approval_status`, `migration_step_index`); several are
  called internally by other extracted kernel functions or tests.
* **Manifest member ceiling**: active member lists in a vault head remain
  bounded by the manifest ceiling (127 members) even with historical
  `epoch_keys` pruning governed by monotonic `min_retained_epoch`.
* **Verification script scope**: `verify.sh` checks exact theorem coverage
  for the 48 `#print axioms` targets in `CheckAxioms.lean` and validates the
  `pionc`, `PION_SRC`, and Aeneas revision pins. It does not run a
  caller-edge check like `proofs/keyset-vault/verify.py`.
