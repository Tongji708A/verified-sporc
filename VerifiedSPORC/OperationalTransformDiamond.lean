import Mathlib.Data.Int.Basic

namespace VerifiedSPORC.OperationalTransformDiamond

/-- Where an existing marker at `idx` moves after a single-character insertion at `p`. -/
def shiftIdx (p idx : ℕ) : ℕ :=
  if p ≤ idx then idx + 1 else idx

/-- Tie-broken operational transform of an insertion index.
`xformPos p1 id1 p2 id2` is the index at which client `id1`'s insert (originally at `p1`)
lands after a concurrent insert by client `id2` at `p2`. A strictly earlier insert shifts
the index right; equal indices are ordered by client id (smaller id first). -/
def xformPos (p1 id1 p2 id2 : ℕ) : ℕ :=
  if p2 < p1 ∨ (p2 = p1 ∧ id2 < id1) then p1 + 1 else p1

/-- Insert `val` at index `p` in an infinite functional buffer.
Indices before `p` are unchanged, index `p` holds `val`, and later indices read the
previous cell. -/
def insArr (p : ℕ) (val : ℤ) (doc : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i < p then doc i else if i = p then val else doc (i - 1)

/-- TP1: the two orders of a pair of concurrent insertions, each transformed against the
other, agree at every index of an arbitrary infinite buffer. -/
theorem ot_functional_buffer_diamond_convergence
    (doc : ℕ → ℤ) (p1 p2 id1 id2 : ℕ) (v1 v2 : ℤ) (h_ne : id1 ≠ id2) :
    ∀ i,
      insArr (xformPos p1 id1 p2 id2) v1 (insArr p2 v2 doc) i =
        insArr (xformPos p2 id2 p1 id1) v2 (insArr p1 v1 doc) i := by
  intro i
  unfold insArr xformPos
  split_ifs <;> first | rfl | omega

theorem ot_shifts_right_when_concurrent_insert_strictly_earlier
    (p1 id1 p2 id2 : ℕ) (h : p2 < p1) :
    xformPos p1 id1 p2 id2 = p1 + 1 := by
  unfold xformPos
  split_ifs <;> omega

theorem ot_preserves_pos_when_concurrent_insert_strictly_later
    (p1 id1 p2 id2 : ℕ) (h : p1 < p2) :
    xformPos p1 id1 p2 id2 = p1 := by
  unfold xformPos
  split_ifs <;> omega

theorem same_position_tie_breaker_asymmetric
    (p id1 id2 : ℕ) (h : id1 < id2) :
    xformPos p id1 p id2 = p ∧ xformPos p id2 p id1 = p + 1 := by
  unfold xformPos
  constructor <;> split_ifs <;> omega

theorem inserted_value_lands_at_exact_target_index
    (p : ℕ) (v : ℤ) (doc : ℕ → ℤ) :
    insArr p v doc p = v := by
  unfold insArr
  split_ifs <;> omega

end VerifiedSPORC.OperationalTransformDiamond
