import FormLang.Architecture.ServiceResidentIssueService

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open ServicePilotRecurring (counter)

/-- Response and service steps in the fixed 64-bit resident projection. -/
theorem Service.measured {ram w d a r b j} (p : Service ram w d a r b j) :
    r = a.result ∧ j ≤ Admission.budget a ∧
    counter b = if Admission.increment a = 0 then counter w else (counter w + 1) % W64 := by
  cases p with
  | reject | cancel => exact ⟨rfl, Nat.le_refl _, rfl⟩
  | invoke _ e reset =>
    refine ⟨reset.answer, ?_, reset.count⟩
    have := e.cost.1
    simp only [Admission.budget, ServiceResidentStage.cost, ServiceResidentStage.copyCost]
    split <;> omega

theorem Service.erasure {ram w d a r b j} (p : Service ram w d a r b j) (zero : w.r 8 = 0) :
    ∀ q, a = .run q → ServicePilotRecurring.Cleared b ∧
      (∀ z, 0x11b900 ≤ z → z < 0x11c100 → byte b z = 0) ∧ b.r 8 = 0 := by
  cases p with
  | reject | cancel => intro q h; cases h
  | invoke _ _ reset =>
    intro _ _
    exact ⟨reset.erased, reset.clean, reset.extra.trans (by rw [zero])⟩

theorem Execution.flag {x e y w} (a : Execution x e y w) : w.r 8 = 0 := by
  have reply := a.result
  cases h : choice x e <;> rw [h] at reply
  · exact reply.2
  · exact reply.2
  · exact reply.2.2

#print axioms Service.measured
#print axioms Service.erasure
#print axioms Execution.flag

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
