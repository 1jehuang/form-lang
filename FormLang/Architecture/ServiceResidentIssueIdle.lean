import FormLang.Architecture.ServiceResidentIssueSequence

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

/-- A final miss sends NEXT and charges only the selector including RET. -/
theorem idle {ram nonce n s x p m last origin} (l : Controller.Live ram nonce n s [] x)
    (cnt : counter x ≤ n) (active : Scheduler.Active x p m)
    (a : Sys.KReady.Progress.Invocation 16 64 p (Sys.KReady.Progress.maskFlag m) last)
    (no : last.output.regs 20 = 0) (f : Controller.Inputs) (c : Kept origin x) :
    ∃ z, Swept ram f nonce origin x [] last [] n s z [] (23+16*last.probes) 0 := by
  obtain ⟨y,miss⟩ := Scheduler.miss active l.sp a no
  have frame := miss.call.frame
  have done := l.transport frame
  have next : Traffic.send (Publish.nextBytes y) = Controller.receipts nonce n [] := by
    rw [(Publish.markers done.seq).1]; rfl
  refine ⟨y,?_,done,miss.after,?_,Controller.Measured.nil frame.count,by rw [frame.count]; exact cnt⟩
  · rw [← next]
    exact .idle (l.mapped (es := []) .idle) miss
  · exact ⟨c.code.frame frame,c.fits.frame frame,ServiceResident.Abort.moved frame c.saved,
      c.stage.transport frame,c.text.move (ServiceResidentWipe.Scrub.scheduled frame)⟩

#print axioms idle

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
