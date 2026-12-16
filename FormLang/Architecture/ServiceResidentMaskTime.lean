import FormLang.Architecture.ServiceResidentMaskFates
import FormLang.Architecture.ServiceResidentMaskBudget

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {f : Supply} {s t : S} {x : XSt} {n : Nat}

/-- Independent timer-only traces, one per potential wake opportunity. -/
def Fair (tr : Nat → Hardware.ServiceIrq.Trace) (P D : Nat) :=
  ∀ j, Hardware.ServiceIrq.Inputs (tr j) 32 P ∧ Hardware.ServiceIrq.Fair (tr j) 32 D ∧
    ServiceResidentIdle.TimerOnly (tr j)

/-- First deliveries supply every finite window in the fixed 64-bit projection.
Bounds count local observation slots, not cycles on a shared clock. -/
theorem Fair.choose {tr P D} (a : Fair tr P D) :
    ∃ k : Nat → Nat, let g : Supply := fun i => some ((tr i).pre (k i));
      (∀ i, k i < P+D ∧ (∀ j, j < k i → (tr i).event j = none) ∧
        (tr i).event (k i) = some 32 ∧ ((tr i).post (k i)).pending 32 = false) ∧
      (∀ i n, Enough g i n) := by
  have delivery := fun i => supplied (a i).1 (a i).2.1 (a i).2.2
  let k := fun i => Classical.choose (delivery i)
  have spec := fun i => Classical.choose_spec (delivery i)
  refine ⟨k, ?_, ?_⟩
  · intro i
    obtain ⟨lt, quiet, hit, _, _, clear⟩ := spec i
    exact ⟨lt, quiet, hit, clear⟩
  · intro i n j _
    obtain ⟨_, _, _, enabled, pending, _⟩ := spec (i+j)
    exact ⟨(tr (i+j)).pre (k (i+j)), rfl, enabled, pending⟩

#print axioms Fair.choose

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
