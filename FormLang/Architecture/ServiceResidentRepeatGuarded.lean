import FormLang.Architecture.ServiceResidentRepeatBatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

theorem guarded {ram nonce n bank fs origin x sel m c}
    (l : Controller.Live ram nonce n bank fs x) (keep : Issue.Kept origin x) (zero : x.r 14 = 0)
    (pick : Scheduler.Pick x sel m c) :
    Refusal.Armed origin sel ∧ Controller.Live ram nonce n bank fs sel ∧
    Controller.CleanStage sel ∧ Issue.Words sel ∧ counter sel = counter x := by
  have live := l.transport pick.frame
  exact ⟨⟨⟨ServiceResident.Abort.moved pick.frame keep.saved,
    keep.text.move (ServiceResidentWipe.Scrub.scheduled pick.frame),
    (Refusal.picked pick live.sp).trans zero⟩, Code.frame keep.code pick.frame, live.sp,
    Controller.source_ready live.ready.source⟩, live, keep.stage.transport pick.frame,
    keep.fits.frame pick.frame, pick.frame.count⟩

#print axioms guarded
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
