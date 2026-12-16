import FormLang.Architecture.ServiceResidentSubmitLead
import FormLang.Architecture.ServiceResidentState

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

private theorem write_mem {x y : XSt} (h : x.m.mem = y.m.mem) (p : Nat) (bs : List UInt8) :
    (write x p bs).m.mem = (write y p bs).m.mem := by
  induction bs generalizing x y p with
  | nil => exact h
  | cons b bs ih =>
    rw [write, write]
    apply ih
    simp only [store, XSt.setM, h]

private theorem ingest_mem {x y : XSt} (h : x.m.mem = y.m.mem) (fs : List Frame) :
    (Intake.ingest x fs).m.mem = (Intake.ingest y fs).m.mem := by
  induction fs generalizing x y with
  | nil => exact h
  | cons f fs ih =>
    exact ih (x := place x f.owner f.packet) (y := place y f.owner f.packet) (write_mem h _ _)

private theorem mark_mem {x y : XSt} (h : x.m.mem = y.m.mem) (m k : Nat) :
    (mark x m k).m.mem = (mark y m k).m.mem := by
  induction k with
  | zero => exact h
  | succ i ih =>
    rw [mark_step, mark_step]
    split
    · simp only [XSt.setM, ih]
    · exact ih

/-- Materializing the live registers does not affect the projected intake memory. -/
theorem full_mem (s : S) {b : Batch} (fit : b.mask < 2^16) :
    (mark (Intake.receive s.base b) b.mask 16).m.mem = (Controller.intake (machine s) b).m.mem := by
  unfold Controller.intake Scheduler.activate
  rw [← mark_eq _ fit]
  apply mark_mem
  unfold Intake.receive
  exact ingest_mem (x := s.base) (y := machine s) rfl _

private theorem ingest_reg (x : XSt) (fs : List Frame) : (Intake.ingest x fs).r 13 = x.r 13 := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => exact (ih (place x f.owner f.packet)).trans (ServiceResidentPacked.write_regs _ _ _ _)

theorem full_reg (s : S) (b : Batch) (r : s.base.r 13 = b.mask) :
    (mark (Intake.receive s.base b) b.mask 16).r 13 = b.mask := by
  suffices keep : ∀ k, (mark (Intake.receive s.base b) b.mask k).r 13 = b.mask from keep 16
  intro k
  induction k with
  | zero => exact (ingest_reg s.base b.submitted).trans r
  | succ i ih => rw [mark_step]; split <;> exact ih

#print axioms full_mem
#print axioms full_reg

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
