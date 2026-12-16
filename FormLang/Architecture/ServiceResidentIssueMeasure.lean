import FormLang.Architecture.ServiceResidentIssueSettled

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Controller
open ServicePilotRecurring (counter)
open ServiceResidentCalls (work)

private theorem by_job (d : Admission.Decision) :
    Admission.increment d = d.job.toList.length ∧
    Admission.budget d = 100*ServiceResidentCalls.bytes d.job.toList + 4217*d.job.toList.length := by
  cases d <;> simp [Admission.increment,Admission.budget,Admission.Decision.job,ServiceResidentCalls.bytes]

/-- Guest accounting for the resumed state, independent of the projected service price. -/
theorem Settled.measure {ram f nonce n s t fs x e y w b j}
    (a : Settled ram f nonce n s t fs x e y w b j) (count : counter x ≤ n) :
    Measured x [e] (complete b e.frame.owner) j := by
  obtain ⟨_, _, d⟩ := a.projected
  have over (z : XSt) : counter (Scheduler.advance (Publish.advance z)) = counter z :=
    (Scheduler.advance_frame _).count.trans (Publish.frame z 0x117018 (by decide))
  have frame : counter (complete b e.frame.owner) = counter b :=
    (over _).trans (a.clearSlot.keep.frame 0x117018 (by decide))
  obtain ⟨inc,amount⟩ := by_job (Admission.choose x e.frame.owner)
  rw [d.selected] at inc amount
  have one : [e].filterMap work = (work e).toList := by cases h : work e <;> simp [h]
  constructor
  · have small : counter x + 1 < W64 := by
      have := d.limit; have := d.number; unfold W64; omega
    rw [frame,a.post.count,one,inc,Nat.mod_eq_of_lt small]
    cases work e <;> rfl
  · rw [← ServiceResidentCalls.charged,one,← amount]
    exact a.post.ticks

#print axioms Settled.measure
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
