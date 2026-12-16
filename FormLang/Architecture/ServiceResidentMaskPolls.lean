import FormLang.Architecture.ServiceResidentMaskPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {s : S} {x : XSt} {f : Supply}

/-- Status polls depend on the operation kind, not the received byte. -/
theorem polls {h : Header} {bs : List Batch} {i j : Nat}
    (w : Traffic.Walk st i (Traffic.rounds h h.start bs) j true (Traffic.rounds h h.start bs))
    (a b : UInt8) : ∃ lo hi, Traffic.Poll st i (.idle a) lo true ∧
      Traffic.Poll st lo (.rx b) hi true ∧ hi ≤ j ∧
      Traffic.Walk st hi (remainder h bs) j true (remainder h bs) := by
  have firstTwo : ∃ u v, Traffic.rounds h h.start bs =
      .idle u :: .rx v :: remainder h bs := by
    cases bs with
    | nil => exact ⟨0, 0, rfl⟩
    | cons c cs => exact ⟨UInt8.ofNat c.mask, UInt8.ofNat (c.mask / 256), rfl⟩
  obtain ⟨u, v, eq⟩ := firstTwo
  rw [eq] at w
  cases w with
  | move low next =>
    cases next with
    | move high rest =>
      obtain ⟨_, env⟩ := Traffic.success_iff.mp rest
      exact ⟨_, _, low, high, Nat.le_trans (Nat.le_add_right _ _) (env.progress (Nat.le_refl _)).2.1, rest⟩

#print axioms polls

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
