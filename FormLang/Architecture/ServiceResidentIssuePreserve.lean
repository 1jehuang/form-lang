import FormLang.Architecture.ServiceResidentIssueService

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open ServiceResidentStage (Ready)

variable {ram w d a r b j}

theorem Service.regs (p : Service ram w d a r b j) :
    b.r RSP = w.r RSP ∧ b.r 13 = w.r 13 ∧ b.r 5 = w.r 5 ∧ b.r 14 = w.r 14 := by
  cases p with
  | reject | cancel => exact ⟨rfl,rfl,rfl,rfl⟩
  | invoke hand guest reset => exact Admission.invoke_regs hand guest reset

theorem Service.fresh (p : Service ram w d a r b j) (l : Preemption.Fresh ram w) :
    Preemption.Fresh ram b := by
  cases p with
  | reject | cancel => exact l
  | invoke _ guest reset =>
    exact ⟨fun a lo top => (reset.frame a (by omega) (by omega)).trans (l.text a lo top),
      reset.idle.trans guest.idle,reset.erased.arena⟩

theorem Service.ready (p : Service ram w d a r b j) (h : Ready w) : Ready b := by
  cases p with
  | reject | cancel => exact h
  | invoke _ _ reset => exact reset.reenter

theorem Service.frame (p : Service ram w d a r b j) (a' : Nat) (lo : 0x11b020 ≤ a')
    (off : a' < 0x11b900 ∨ 0x11c100 ≤ a') : b.m.mem a' = w.m.mem a' := by
  cases p with
  | reject | cancel => rfl
  | invoke _ _ reset => exact reset.frame a' lo off

#print axioms Service.regs
#print axioms Service.fresh
#print axioms Service.ready
#print axioms Service.frame

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
