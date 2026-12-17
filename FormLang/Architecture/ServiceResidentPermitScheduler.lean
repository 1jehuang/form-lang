import FormLang.Architecture.ServiceResidentRenew

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

private theorem enter_preserves (s : Scheduler.Site) (x : XSt) :
    (Scheduler.enter s x).r 15 = x.r 15 := by
  have push (t : XSt) : (exec1 (.push 0) t).r 15 = t.r 15 := by
    have store (u : XSt) : (x86 (.st RSP 0) u).r = u.r := by
      simp only [x86, X86.step]
      split <;> rfl
    simp only [exec1, store]
    rfl
  exact (push ((Scheduler.arguments s x).set 0 (s.pc + 5))).trans (by cases s <;> rfl)

theorem returned {s x y m c} (r : Scheduler.Returned s x y m c) : y.r 15 = x.r 15 := by
  obtain ⟨_, _, run, _, rfl⟩ := r.path
  exact (run.preserved 15 (by decide)).trans (enter_preserves s x)

theorem picked {x y m c} (r : Scheduler.Pick x y m c) : y.r 15 = x.r 15 := by
  obtain ⟨_, call, _, _, rfl⟩ := r.call
  have h := returned call
  exact h

theorem entered (x : XSt) : (Scheduler.enter .probe x).r 15 = x.r 15 :=
  enter_preserves .probe x

#print axioms returned
#print axioms picked
#print axioms entered

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
