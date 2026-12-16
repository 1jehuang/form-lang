import FormLang.Sys.KResidentReview
import FormLang.Sys.KResidentOffer

/-! One successful prefix of the private protocol. These logs are proof
indices, not retained runtime state. A prefix can end immediately after
any verdict. Neither a successful shutdown nor a guest response is assumed. -/
namespace FormLang.Sys.KResident.Review

structure Exchange where
  data : Bytes
  retained : Bytes
  rows : Bytes

/-- Only the positive verdict is a service grant. Raw fixture rounds
containing a local refusal are deliberately not constructors. -/
inductive Approved (h : Header) : State → Book → List Exchange → State → Book → Prop where
  | nil (s m) : Approved h s m [] s m
  | cons {s m a t next rest u n}
      (turn : Stream.step? h s a.data = some (.turn t))
      (settled : confirm? h s m a.data a.retained a.rows = some (next,true))
      (more : Approved h t.after next rest u n) :
      Approved h s m (a :: rest) u n

/-- Share the exact parsed batch between prediction and settlement. -/
theorem round {h s m a t next} (turn : Stream.step? h s (Exchange.data a) = some (.turn t))
    (settled : confirm? h s m a.data a.retained a.rows = some (next,true)) :
    ∃ b changes, Batch.Valid h s b ∧ a.data = b.bytes ∧ a.retained = a.data ∧
      t = play s b ∧ decode b.mask a.rows = some changes ∧
      apply? m b.submitted changes = some (next,true) := by
  obtain ⟨b,changes,valid,body,copy,rows,ok⟩ := confirm_iff.mp settled
  have predicted := (Stream.step?_turn_iff (t := play s b)).mpr ⟨b,valid,rfl,body⟩
  rw [predicted] at turn
  cases turn
  exact ⟨b,changes,valid,body,copy,rfl,rows,ok⟩

#print axioms round
end FormLang.Sys.KResident.Review
