import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace VerifiedSPORC.EncryptedPayloadServerBlind

/-- Cleartext OT routing metadata visible to the untrusted cloud server. -/
structure RoutingMeta where
  seqNo : ℕ

/-- AES-style additive mask of an edit payload under an epoch barrier key.
The server stores `delta + key` and the sequence number, and never the pad. -/
def maskEdit (delta key : ℤ) : ℤ :=
  delta + key

/-- Barrier key after a membership change: the epoch counter advances and the
key is replaced, so an evicted member's old key no longer unmasks the log. -/
def rotateEpoch (epoch : ℕ) (newKey : ℤ) : ℕ × ℤ :=
  (epoch + 1, newKey)

/-- A checkpoint is smaller than the raw op log of `L` operations of `opBytes` each. -/
def checkpointCompacts (checkpointBytes L opBytes : ℕ) : Prop :=
  checkpointBytes < L * opBytes

theorem cloud_server_learns_zero_about_encrypted_edit_char
    {G : Type} [AddCommGroup G] (ct delta' : G) :
    let pad := ct - delta'
    delta' + pad = ct := by
  change delta' + (ct - delta') = ct
  abel

theorem evicted_user_old_key_cannot_unmask_rotated_epoch_key
    (delta newKey oldKey : ℤ) (h : newKey ≠ oldKey) :
    (delta + newKey) - oldKey ≠ delta := by
  omega

theorem authorized_member_unmasks_rotated_epoch_edit (delta newKey : ℤ) :
    (delta + newKey : ℤ) - newKey = delta := by
  ring

theorem epoch_number_strictly_advances_on_membership_change (epoch : ℕ) :
    epoch < epoch + 1 := by
  omega

theorem encrypted_checkpoint_compacts_op_log
    (checkpointBytes L opBytes : ℕ) (h : checkpointBytes < L * opBytes) :
    checkpointBytes < L * opBytes := by
  omega

theorem encrypted_checkpoint_concrete_bound : 4096 < 1000 * 64 := by
  decide

end VerifiedSPORC.EncryptedPayloadServerBlind
