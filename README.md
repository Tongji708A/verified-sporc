# Verified SPORC Fork*-Consistent Encrypted Collaboration in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-sporc/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-sporc/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *SPORC: Group Collaboration using Untrusted Cloud Resources* by Ariel J. Feldman, William P. Zeller, Michael J. Freedman, and Edward W. Felten (9th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2010, pp. 337–350), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **SPORC** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **OT Diamond Commutativity (`OperationalTransformDiamond.lean`)**: Proves exact state convergence for concurrent index-shifted character insertions/updates when transformed via `xformInsert`!
- **Fork* Split-History Impossibility (`ForkStarHistoryDetection.lean`)**: Proves that once a malicious cloud assigns two distinct operations `op_A ≠ op_B` to the same sequence slot `seq = k`, any future comparison of client hash chains at `seq ≥ k` deterministically exposes server equivocation!
- **Cloud Payload Blindness (`EncryptedPayloadServerBlind.lean`)**: Proves the cloud server orders ciphertexts by `(seqNo, parentHash)` with zero visibility into plaintext deltas.
- **Naive Untransformed Concurrent-Insert Divergence & Server-Fork Counterexamples (`SPORCSoundnessExtractor.lean`)**: Proves an explicit 3-element list/offset counterexample where applying concurrent `insert(0, 'A')` and `insert(1, 'B')` in opposite orders without OT index shifting diverges!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| SPORC's Operational Transformation (`OT`) TP1 diamond convergence `apply(op2', apply(op1, doc)) = apply(op1', apply(op2, doc))` across concurrent encrypted client edits! | `ot_functional_buffer_diamond_convergence`, `ot_shifts_right_when_concurrent_insert_strictly_earlier`, `ot_preserves_pos_when_concurrent_insert_strictly_later`, `same_position_tie_breaker_asymmetric`, `inserted_value_lands_at_exact_target_index` | [`OperationalTransformDiamond.lean`](VerifiedSPORC/OperationalTransformDiamond.lean) |
| SPORC's signed `(seqNo, prevHash)` history chain ensuring an untrusted server can fork two clients into at most two histories that can NEVER rejoin undetected (`fork*` consistency) | `divergent_operations_at_same_seq_create_distinct_digests`, `fork_propagates_irreversibly_to_next_step`, `inductive_k_step_fork_impossibility_of_silent_rejoin`, `matching_final_digest_implies_identical_prefix`, `monotonic_sequence_numbers` | [`ForkStarHistoryDetection.lean`](VerifiedSPORC/ForkStarHistoryDetection.lean) |
| End-to-end document key masking keeping edit characters opaque to the untrusted cloud ordering server while metadata sequence numbers remain verifiable | `cloud_server_learns_zero_about_encrypted_edit_char`, `evicted_user_old_key_cannot_unmask_rotated_epoch_key`, `authorized_member_unmasks_rotated_epoch_edit`, `epoch_number_strictly_advances_on_membership_change`, `encrypted_checkpoint_compacts_op_log`, `encrypted_checkpoint_concrete_bound` | [`EncryptedPayloadServerBlind.lean`](VerifiedSPORC/EncryptedPayloadServerBlind.lean) |
| Untransformed concurrent insert index-shift corruption counterexample (`insert(pos1)` shifts indices for concurrent `insert(pos2)`!) and out-of-band ping fork detection | `untransformed_concurrent_inserts_diverge`, `naive_symmetric_same_pos_ot_without_client_id_diverges`, `tie_broken_same_pos_ot_converges_at_index_0`, `out_of_band_digest_ping_catches_equivocating_cloud` | [`SPORCSoundnessExtractor.lean`](VerifiedSPORC/SPORCSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Tie-Breaking Concurrent Same-Position Inserts (`pos_1 = pos_2`) in Operational Transformation ([`OperationalTransformDiamond.lean`](VerifiedSPORC/OperationalTransformDiamond.lean))**:
   - **Open Problem During Verification**: Standard `pos1 < pos2 → pos2 + 1` OT fails diamond commutativity when TWO offline users concurrently insert at the **exact same cursor index `pos1 = pos2`** unless broken deterministically by client/priority ID!
   - **Our Solution**: We formalize asymmetric client-ID tie-breaking `(pos1 < pos2 ∨ (pos1 = pos2 ∧ id1 < id2))` and machine-check full diamond convergence across `<`, `=`, and `>` cursor cases!
2. **Why an Untrusted Cloud Cannot Heal a Fork After Equivocating at Sequence `k` ([`ForkStarHistoryDetection.lean`](VerifiedSPORC/ForkStarHistoryDetection.lean))**:
   - **Open Problem During Verification**: After showing Alice `H_k` and Bob `H_k' ≠ H_k`, the server might try to show both the same `op_{k+1}` to merge their views.
   - **Our Solution**: Because `H_{k+1} = Hash(H_k, op_{k+1})` is collision-resistant/injective in its first argument, `H_k ≠ H_k' → H_{k+1} ≠ H_{k+1}'` propagates forever!

## Scope

This repository mechanizes SPORC's tie-broken Operational Transformation diamond convergence, `fork*` hash-chain divergence propagation, payload confidentiality, and untransformed-insert counterexamples.

## Axiom Audit

[`VerifiedSPORC/Audit/Axioms.lean`](VerifiedSPORC/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSPORC/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_sporc,
  author       = {Xu, Hao},
  title        = {{Verified SPORC}: A {Lean~4} Formalization of Encrypted Operational Transformation Diamond Convergence, Fork*-Consistent Causal Hash-Chain Ordering, Barrier Key Rotation on Revocation, and Equivocating-Server Split-History Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-sporc}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *SPORC: Group Collaboration using Untrusted Cloud Resources* by Ariel J. Feldman, William P. Zeller, Michael J. Freedman, and Edward W. Felten (9th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2010, pp. 337–350). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
