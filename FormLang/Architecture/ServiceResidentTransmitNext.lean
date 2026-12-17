import FormLang.Architecture.ServiceResidentTransmitPorts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

open ServiceResidentPacked (clear place write_regs)

theorem complete {x} (p : Ports x) (i : Nat) : Ports (Controller.complete x i) := by
  have step (y : XSt) (h : Ports y) : Ports (Scheduler.advance (Publish.advance y)) := by
    simpa [Ports, Scheduler.advance, Publish.advance] using h
  unfold Controller.complete Controller.publish
  apply step
  unfold Ports clear
  rw [write_regs, write_regs]
  exact p

private theorem ingest_regs (x : XSt) (fs : List Sys.KServiceSession.Frame) (q : Nat) :
    (Intake.ingest x fs).r q = x.r q := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih =>
    exact (ih (place x f.owner f.packet)).trans (write_regs ..)

theorem intake {x} (p : Ports x) (b : Sys.KResident.Batch) : Ports (Controller.intake x b) := by
  simpa [Ports, Controller.intake, Scheduler.activate, Scheduler.mark_regs, Intake.receive,
    ingest_regs] using p

#print axioms complete
#print axioms intake

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
