import FormLang.Sys.KServiceMailboxPrivacy

/-!
# Mailbox accounting over mixed event traces

Count commits, not offers or reads. Rejected packets still cost one slot and
contribute their full admitted length. Overflow costs one slot but contributes
zero bytes, as specified by `Input.bytes`. This does not bound producer I/O.
-/
namespace FormLang.Sys.KServiceMailbox
open KServiceABI KServiceSession KServiceAdmission

/-- Replaying just the committed frames through admission consumes exactly the
retained credits, with no pending suffix. -/
theorem history_intake {w fs rs u} (h : History w fs rs u) :
    intake (unpack w).state.credits fs = ⟨fs, [], (unpack u).state.credits⟩ := by
  induction h with
  | nil => rfl
  | cons ok _ _ _ ih =>
    obtain ⟨_,_,step⟩ := exact_step ok
    obtain ⟨_,_,_,poll⟩ := KServiceArbiter.delivers step
    simp only [intake, (KServicePump.correct poll).1, ih]

/-- Global and per-channel conservation, irrespective of response status. -/
theorem committed_counts (d : Device) (es : List Event) :
    (es.foldl act d).words.slots.toNat + (committedFrames d es).length = d.words.slots.toNat ∧
    ∀ i : Bool, (ticket (es.foldl act d) i).toNat + count i.toNat (committedFrames d es) =
      (ticket d i).toNat := by
  have h := committed_history d es
  have a := accounting (unpack d.words).state.credits (committedFrames d es)
  rw [history_intake h] at a
  refine ⟨a.2.1, fun i => ?_⟩
  cases i
  · exact a.2.2.1 0
  · exact a.2.2.1 1

/-- The ABI input bound applies even when decoding fails. -/
theorem history_bytes {w fs rs u} (h : History w fs rs u) :
    (fs.map fun f => f.packet.length).sum ≤ 268 * fs.length := by
  induction h with
  | nil => simp
  | @cons w m i p t f r fs rs u _ src _ _ ih =>
    have bound : f.length ≤ 268 := by
      obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp src
      cases x with
      | overflow => exact Nat.zero_le _
      | packet _ bounded => exact bounded
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Aggregate admitted bytes are bounded by the actual global slot debit. -/
theorem committed_bytes (d : Device) (es : List Event) :
    ((committedFrames d es).map fun f => f.packet.length).sum ≤
      268 * (d.words.slots.toNat - (es.foldl act d).words.slots.toNat) := by
  have total := (committed_counts d es).1
  rw [← total, Nat.add_sub_cancel_left]
  exact history_bytes (committed_history d es)

end FormLang.Sys.KServiceMailbox
