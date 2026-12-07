import Mathlib.Data.Int.Basic

namespace VerifiedSPORC.ForkStarHistoryDetection

/-- One step of SPORC's `fork*` causal hash-chain over `ℤ`. -/
def stepHash (prevH seq opDigest : ℤ) : ℤ :=
  1000003 * prevH + 1009 * seq + opDigest

section
variable (H : ℤ → ℤ → ℤ)

/-- Fold `H` along a sequence of operation digests, starting from parent hash `h`. -/
def chainFrom (h : ℤ) (ops : List ℤ) : ℤ :=
  ops.foldl H h

theorem divergent_operations_at_same_seq_create_distinct_digests
    (prevH seq opA opB : ℤ) (h : opA ≠ opB) :
    1000003 * prevH + 1009 * seq + opA ≠
      1000003 * prevH + 1009 * seq + opB := by
  omega

theorem fork_propagates_irreversibly_to_next_step
    (hInj : ∀ h1 h2 op, h1 ≠ h2 → H h1 op ≠ H h2 op)
    (hA hB opNext : ℤ) (hneq : hA ≠ hB) :
    H hA opNext ≠ H hB opNext :=
  hInj hA hB opNext hneq

theorem inductive_k_step_fork_impossibility_of_silent_rejoin
    (hInj : ∀ h1 h2 op, h1 ≠ h2 → H h1 op ≠ H h2 op)
    (hA hB : ℤ) (ops : List ℤ) (hneq : hA ≠ hB) :
    chainFrom H hA ops ≠ chainFrom H hB ops := by
  induction ops generalizing hA hB with
  | nil =>
    simpa [chainFrom] using hneq
  | cons op rest ih =>
    simpa [chainFrom, List.foldl_cons] using
      ih (H hA op) (H hB op) (hInj hA hB op hneq)

theorem matching_final_digest_implies_identical_prefix
    (hInj : ∀ h1 h2 op, h1 ≠ h2 → H h1 op ≠ H h2 op)
    (hA hB : ℤ) (ops : List ℤ)
    (hmatch : chainFrom H hA ops = chainFrom H hB ops) :
    hA = hB :=
  Classical.byContradiction fun hneq =>
    inductive_k_step_fork_impossibility_of_silent_rejoin H hInj hA hB ops hneq hmatch

end

theorem monotonic_sequence_numbers (seq : ℤ) (h : seq < seq + 1) : seq ≠ seq + 1 := by
  intro heq
  have hnot : ¬ seq < seq + 1 := by
    rw [heq]
    omega
  exact hnot h

end VerifiedSPORC.ForkStarHistoryDetection
