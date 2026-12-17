import FormLang.Architecture.ServiceResidentAnswerTest
import FormLang.Architecture.ServiceResidentAnswerCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

def malformed (x : XSt) : Prop :=
  ¬((x.r 0 = 0 ∧ x.r 2 = 0) ∨ (x.r 0 = 1 ∧ x.r 2 < 256))

def faultTicks (x : XSt) := if x.r 0 = 1 then 6 else 4

/-- From the answer tests, a malformed pair exits at the fault frontier only. -/
theorem refusal {i : Nat} {x : XSt} (text : Text x.m.mem) (bad : malformed x) :
    ∃ y : XSt, Trail i (faultTicks x) ⟨0x11ea01,x⟩ ⟨0x11e77c,y⟩ ∧ y.m.mem = x.m.mem ∧
      ∀ k v, run k ⟨0x11ea01,x⟩ = some v → v.pc ≠ 0x11e848 := by
  have fault : ∃ y : XSt, Trail i (faultTicks x) ⟨0x11ea01,x⟩ ⟨0x11e77c,y⟩ ∧
      y.m.mem = x.m.mem := by
    obtain ⟨a, start, mem, regs⟩ := tests (i := i) (x := x) text
    unfold faultTicks
    by_cases one : x.r 0 = 1
    · rw [ite_eq_left one]
      rw [ite_eq_right (show x.r 0 ≠ 0 by omega), ite_eq_left one] at start
      obtain ⟨b, last, same, _⟩ := threshold (i := i) (x := a) (mem.symm ▸ text)
      have large : ¬x.r 2 < 256 := fun lt => bad (.inr ⟨one, lt⟩)
      rw [regs 2 (by decide), ite_eq_right large] at last
      exact ⟨b, start.join last, same.trans mem⟩
    · rw [ite_eq_right one]
      refine ⟨a, ?_, mem⟩
      by_cases zero : x.r 0 = 0
      · have ne : x.r 2 ≠ 0 := fun eq => bad (.inl ⟨zero, eq⟩)
        rwa [ite_eq_left zero, ite_eq_right ne] at start
      · rwa [ite_eq_right zero, ite_eq_right one] at start
  obtain ⟨y, trail, mem⟩ := fault
  refine ⟨y, trail, mem, ?_⟩
  intro k v hv pub
  have eq := (trail.first (.inl rfl) k).2.1.mp ⟨v, hv, .inr pub⟩
  subst k
  cases Option.some.inj (trail.run.symm.trans hv)
  exact absurd pub (show (0x11e77c : Nat) ≠ 0x11e848 by decide)

#print axioms refusal

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
