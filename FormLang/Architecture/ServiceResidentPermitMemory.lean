import FormLang.Architecture.ServiceResidentRenew

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open ServicePilotWirePoll (Status)

open ServiceResidentPacked (clear place write_regs)

theorem complete (x : XSt) (i : Nat) : (Controller.complete x i).r 15 = x.r 15 := by
  have step (y : XSt) : (Scheduler.advance (Publish.advance y)).r 15 = y.r 15 := by
    simp [Scheduler.advance, Publish.advance]
  unfold Controller.complete Controller.publish
  rw [step]
  unfold clear
  rw [write_regs]

private theorem ingest_regs (x : XSt) (fs : List Sys.KServiceSession.Frame) (q : Nat) :
    (Intake.ingest x fs).r q = x.r q := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih =>
    exact (ih (place x f.owner f.packet)).trans (write_regs ..)

theorem intake (x : XSt) (b : Sys.KResident.Batch) : (Controller.intake x b).r 15 = x.r 15 := by
  simp [Controller.intake, Scheduler.activate, Scheduler.mark_regs, Intake.receive,
    ingest_regs]

#print axioms complete
#print axioms intake

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
