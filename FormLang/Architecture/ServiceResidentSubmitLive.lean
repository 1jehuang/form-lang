import FormLang.Architecture.ServiceResidentSubmitEquiv
import FormLang.Architecture.ServiceResidentSubmitDispatch
import FormLang.Architecture.ServiceResidentEnrollDrain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

/-- Pre-CALL obligations in the fixed 64-bit resident projection. -/
theorem live {ram x h s} {b : Batch} {c : Core} (a : Enroll.Prepared ram x h s)
    (ok : b.Valid h h.start) (r : s.base.r 13 = b.mask) (sp : c.sp = s.sp)
    (eq : c.base = mark (Intake.receive s.base b) b.mask 16)
    (i ax dx : Nat) (z f : Bool) :
    let y := machine (point (saved c) 0x11e541 i ax 0 dx z f)
    Controller.Live ram h.nonce h.start.count (bank h.start.accounts)
      ((play h.start b).entries.map Entry.frame) y ∧
    Scheduler.Active y (Sys.Kernel.rec h.start.cursor) b.mask ∧
    ServicePilotRecurring.counter y = 0 := by
  intro y
  obtain ⟨l, active, count⟩ := Controller.load ok (by change 15 < 16; decide) a.ready a.ring
  have mem : y.m.mem = (Controller.intake (machine s) b).m.mem := by
    change c.base.m.mem = _
    rw [eq, full_mem s ok.maskFits]
  have stack : y.r RSP = (Controller.intake (machine s) b).r RSP :=
    sp.trans (a.ready.sp.trans l.sp.symm)
  refine ⟨l.transport ⟨stack, fun p _ _ => congrFun mem p⟩,
    ⟨active.toTable.transport (fun p _ => congrFun mem p), ?_⟩,
    (congrFun mem 0x117018).trans (count.trans a.zero)⟩
  change c.base.r 13 = _
  rw [eq, full_reg s b r]

#print axioms live
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
