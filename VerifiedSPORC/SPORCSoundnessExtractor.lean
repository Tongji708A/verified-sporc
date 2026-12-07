import Mathlib.Data.Int.Basic

namespace VerifiedSPORC.SPORCSoundnessExtractor

/-- Insert `val` at index `p` in an infinite functional buffer.
Indices before `p` are unchanged, index `p` holds `val`, and later indices read the
previous cell. -/
def insArr (p : ℕ) (val : ℤ) (doc : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i < p then doc i else if i = p then val else doc (i - 1)

/-- Initial empty document: every cell is zero. -/
def doc0 : ℕ → ℤ := fun _ => 0

/-- Buggy symmetric transform: when two inserts share a position, both indices shift.
No client-id comparison breaks the tie, so the two application orders disagree. -/
def xformBug (p1 p2 : ℕ) : ℕ :=
  if p2 ≤ p1 then p1 + 1 else p1

/-- Tie-broken operational transform of an insertion index.
Equal positions are ordered by client id (smaller id stays put; larger id shifts). -/
def xformPos (p1 id1 p2 id2 : ℕ) : ℕ :=
  if p2 < p1 ∨ (p2 = p1 ∧ id2 < id1) then p1 + 1 else p1

/-- Concurrent inserts applied at their original indices (no operational transform)
leave the two replicas permanently different at index 1. -/
theorem untransformed_concurrent_inserts_diverge :
    insArr 0 10 (insArr 1 20 doc0) 1 ≠ insArr 1 20 (insArr 0 10 doc0) 1 := by
  decide

/-- Same-position inserts transformed by the symmetric rule diverge at index 0:
one order stores 20 there and the other stores 10. -/
theorem naive_symmetric_same_pos_ot_without_client_id_diverges :
    insArr (xformBug 0 0) 10 (insArr 0 20 doc0) 0 = 20 ∧
      insArr (xformBug 0 0) 20 (insArr 0 10 doc0) 0 = 10 := by
  decide

/-- With client ids `1 < 2`, both application orders place 10 at index 0 and 20 at index 1. -/
theorem tie_broken_same_pos_ot_converges_at_index_0 :
    (1 : ℕ) < 2 ∧
      insArr (xformPos 0 1 0 2) 10 (insArr 0 20 doc0) 0 = 10 ∧
        insArr (xformPos 0 1 0 2) 10 (insArr 0 20 doc0) 1 = 20 ∧
          insArr (xformPos 0 2 0 1) 20 (insArr 0 10 doc0) 0 = 10 ∧
            insArr (xformPos 0 2 0 1) 20 (insArr 0 10 doc0) 1 = 20 := by
  decide

/-- An out-of-band digest comparison rejects a cloud that sent different digests. -/
theorem out_of_band_digest_ping_catches_equivocating_cloud
    {α : Type} [DecidableEq α] (digestAlice digestBob : α)
    (h : digestAlice ≠ digestBob) :
    (digestAlice == digestBob) = false := by
  simp [h]

end VerifiedSPORC.SPORCSoundnessExtractor
