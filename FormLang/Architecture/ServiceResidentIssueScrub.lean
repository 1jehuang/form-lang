import FormLang.Architecture.ServiceResidentIssueSettle
import FormLang.Architecture.ServiceResidentScrubChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open ServicePilotLiveDecode (bytes)
open ServiceResidentWipe.Scrub (Text Site scheduled at_low path_low guest_low)

private theorem serviceLow {ram w d decision response b j}
    (p : Service ram w d decision response b j) (a : Nat) (lo : a < 0x101000) :
    b.m.mem a = w.m.mem a := by
  cases p with
  | reject | cancel => rfl
  | invoke hand e result =>
    obtain ⟨_,_,cl,_,_,p,_,_,ep,done⟩ := e.run
    have stack := result.post.stack.lo
    rw [ServicePilotRestoreRaw.off _ _ (by unfold ServicePilotKeptMasked.Masked; omega),
      result.post.frame _ (by unfold ServiceResidentReset.Written; omega),
      e.fills.off _ (by
        intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega),
      at_low resident_checks e.start.context ep done a lo, path_low cl p a lo,
      e.ref.entry, guest_low e.start a lo, hand.below a (by omega)]

/-- Both scrub windows survive the actual issue, service and reply in the resident projection. -/
theorem Settled.text {ram f nonce n s t fs x e y w b j}
    (a : Settled ram f nonce n s t fs x e y w b j) (txt : ServiceResidentWipe.Scrub.Text (bytes x)) :
    ServiceResidentWipe.Scrub.Text (bytes (Controller.complete b e.frame.owner)) := by
  refine ServiceResidentWipe.Scrub.Text.move (x := Controller.publish b e.frame.owner) ?_ (scheduled (Scheduler.advance_frame _))
  apply txt.move
  intro u loc
  unfold Site at loc
  refine (a.output.frame u (by omega)).trans ((a.clearSlot.keep.frame u (by omega)).trans
    (Eq.trans ?_ ((a.issue.mirror u (by omega) (by omega)).trans
      (Admission.frame x a.issue.parsed.row.owner u (by omega)))))
  rcases loc with lo | hi
  · exact serviceLow a.service u lo
  · exact a.service.frame u (by omega) (by omega)

#print axioms Settled.text
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
