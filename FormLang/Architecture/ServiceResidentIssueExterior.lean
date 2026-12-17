import FormLang.Architecture.ServiceResidentIssueAgain
import FormLang.Architecture.ServiceResidentOuterServe
import FormLang.Architecture.ServiceResidentOuterFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)

open ServiceResidentDma (reserved)
open ServiceResidentWipe.Scrub (at_low path_low guest_low)

private theorem exteriorLow {ram w d decision response b j}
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

/-- Exterior RAM at each actual issue, service, clear and publish boundary. -/
theorem Settled.exterior {ram f nonce n s t fs x e y w b j}
    (d : Settled ram f nonce n s t fs x e y w b j) :
    Outer.Keeps x w ∧ Outer.Keeps w b ∧
    Outer.Keeps b (ServiceResidentPacked.clear b e.frame.owner) ∧
    Outer.Keeps (ServiceResidentPacked.clear b e.frame.owner) (Controller.publish b e.frame.owner) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a off <;> unfold reserved at off
  · exact (d.issue.mirror a (by omega) (by omega)).trans
      (Admission.frame x d.issue.parsed.row.owner a (by omega))
  · by_cases low : a < 0x100000
    · exact exteriorLow d.service a (by omega)
    · exact d.service.frame a (by omega) (by omega)
  · exact d.clearSlot.keep.frame a (by omega)
  · exact d.output.frame a (by omega)

theorem Sweep.exterior {ram f nonce last x cs es z xs ops a k}
    (s : Sweep ram f nonce last x cs es z xs ops a k) : Outer.Keeps x z := by
  induction s with
  | idle _ miss => exact Outer.scheduled miss.call.frame
  | hit _ pick _ _ _ d _ ih =>
    obtain ⟨issue, service, clear, publish⟩ := d.exterior
    exact (Outer.scheduled pick.frame).trans (issue.trans (service.trans
      (clear.trans (publish.trans ((Outer.advance _).trans ih)))))

#print axioms Settled.exterior
#print axioms Sweep.exterior

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
