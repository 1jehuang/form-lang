import FormLang.Architecture.ServiceResidentIssueSettle
import FormLang.Architecture.ServiceResidentIssueKept

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

private theorem bankComplete {t z i} (h : Admission.Holds t (Controller.publish z i)) :
    Admission.Holds t (Controller.complete z i) := by
  apply h.transport
  intro u lo hi
  exact (Scheduler.advance_frame _).keep u (by unfold Scheduler.GP; omega)
    (by unfold Scheduler.Private; omega)

/-- Transfer word bounds through the common bank, not through CPU or price equality. -/
theorem Settled.retained {ram f nonce n s t fs x e y w b j}
    (a : Settled ram f nonce n s t fs x e y w b j) (words : Words x) :
    Code (Controller.complete b e.frame.owner).m.mem ∧ Words (Controller.complete b e.frame.owner) := by
  constructor
  · apply Code.frame _ (Scheduler.advance_frame (Controller.publish b e.frame.owner))
    apply a.origin.code.keep
    intro u lo _
    exact (a.output.frame u (by omega)).trans
      ((a.clearSlot.keep.frame u (by omega)).trans (a.post.slots u (by omega)))
  · obtain ⟨v,k,d⟩ := a.projected
    intro i hi
    rw [bankComplete (z := b) (i := e.frame.owner) a.output.bank i hi,
      ← bankComplete (z := v) (i := e.frame.owner) d.output.bank i hi]
    exact words.delivered d i hi

theorem guard {m} (c : Code m) : Gate.Text m := by
  constructor
  have code := Scheduler.linked.code
  simp only [Scheduler.windows, Bool.and_eq_true] at code
  exact (c 0x11e550 93 (by decide) (by decide)).trans
    (congrArg (fun b : ByteArray => b.data.toList) (eq_of_beq code.1.2))

#print axioms Settled.retained
#print axioms guard

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
