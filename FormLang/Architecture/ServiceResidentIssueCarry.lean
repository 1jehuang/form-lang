import FormLang.Architecture.ServiceResidentIssueExecution

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

theorem Execution.mirror {x e y w} (a : Execution x e y w) :
    Mirrors (Admission.issue x e.frame.owner) w := by
  have m := a.mem
  cases h : e.frame.decode with
  | none =>
    have reject := (a.parsed.refused h).1
    simp only [backing, h, Option.isNone_none, ite_true, choice, reject, writes] at m
    intro b _ _
    rw [m, Admission.issue, reject]
    rfl
  | some q =>
    apply same
    simpa [backing, h, current, choice] using m

theorem Execution.regs {x e y w} (a : Execution x e y w) :
    w.r RSP = x.r RSP ∧ w.r 13 = x.r 13 ∧ w.r 5 = x.r 5 ∧ w.r 14 = x.r 14 := by
  have p := a.parsed.result.path.frame
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine Eq.trans (a.path.regs _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (p.regs _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> decide

open ServiceResidentStage

/-- Transfer to the actual endpoint in the fixed 64-bit resident projection. -/
theorem Execution.live {ram f nonce n s t fs x e v k y w} (a : Execution x e y w)
    (o : Packet.Origin ram f nonce x e) (d : Controller.Delivery ram f nonce n s t fs x e v k) :
    Admission.Holds t w ∧ Ready w ∧ Preemption.Fresh ram w ∧
    (∀ q, choice x e = .run q → Paid e.frame.owner q w) := by
  have m := a.mirror
  have sp : w.r RSP = y.r RSP := by apply a.path.regs <;> decide
  obtain ⟨bank, ready, paid⟩ := handoff d o a.parsed m sp (by
    intro q run
    refine ⟨(a.paid q run).1, ?_, ?_⟩ <;> apply a.path.regs <;> decide)
  refine ⟨bank, ready, d.before.fresh.transport ?_, paid⟩
  intro b hb
  exact (m b (by omega) (by omega)).trans (Admission.frame x a.parsed.row.owner b (by omega))

#print axioms Execution.mirror
#print axioms Execution.regs
#print axioms Execution.live

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
