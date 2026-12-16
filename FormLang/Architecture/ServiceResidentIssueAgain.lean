import FormLang.Architecture.ServiceResidentIssueSequence
import FormLang.Architecture.ServiceResidentIssueRetained
import FormLang.Architecture.ServiceResidentIssueScrub
import FormLang.Architecture.ServiceResidentIssueSanitized
import FormLang.Architecture.ServiceResidentIssueStack
import FormLang.Architecture.ServiceResidentIssueIntake
import FormLang.Architecture.ServiceResidentAbortStack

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

theorem Kept.after {origin x u m c ram f nonce n s t fs e y w b j}
    (k : Kept origin x) (pick : Scheduler.Pick x u m c)
    (d : Settled ram f nonce n s t fs u e y w b j) :
    Kept origin (Controller.complete b e.frame.owner) := by
  obtain ⟨code, fits⟩ := d.retained (k.fits.frame pick.frame)
  have clean := d.sanitized (k.stage.transport pick.frame)
  exact ⟨code, fits, d.saved (ServiceResident.Abort.picked pick k.saved),
    clean.stage.transport (Scheduler.advance_frame _),
    d.text (k.text.move (ServiceResidentWipe.Scrub.scheduled pick.frame))⟩

theorem Kept.intake {origin x ram h s b} (k : Kept origin x) (ok : Batch.Valid h s b)
    (hi : s.cursor < 16) (l : Controller.Live ram h.nonce s.count (bank s.accounts) [] x) :
    Kept origin (Controller.intake x b) := by
  refine ⟨k.code.intake ok hi l.pending, k.fits.intake ok, ?_, k.stage.intake ok hi l,
    k.text.move (ServiceResidentWipe.Scrub.received ok hi l.pending)⟩
  apply ServiceResident.Abort.moved (Scheduler.activate_frame _ _)
  have keep := (Intake.load ok hi l.pending).2.2
  exact k.saved.transport fun a lo hi => keep _ (by omega)

#print axioms Kept.after
#print axioms Kept.intake

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
