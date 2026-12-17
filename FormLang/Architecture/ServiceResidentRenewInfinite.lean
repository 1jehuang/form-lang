import FormLang.Architecture.ServiceResidentRenewDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

/-- Every finite cut of an indefinitely idle reader remains active. -/
theorem forever {x st d f s} (h : Mask.Forever st d f s) (ie : Bool) (k : Nat) :
    ∃ v, Done.runAt x ie st d f k (Done.hand ie s) = some (.active v) ∧
      Mask.Path st d f k s v ∧ ¬ Done.Terminal (.active v) := by
  obtain ⟨v, path, _, off⟩ := h.every k
  have live : Done.hand ie v = .active v := ite_eq_right (fun eq => off (.inl eq))
  refine ⟨v, ?_, path, fun eq => off (.inr (.inr eq))⟩
  rw [Done.active_run (Done.prior path), live]

/-- With no wake, the parked cut is active but has no successor. -/
theorem stuck {x st d f s n t} (h : Mask.Stuck st d f s n t) (ie : Bool) :
    Done.runAt x ie st d f n (Done.hand ie s) = some (.active t) ∧
    (∀ k, n < k → Done.runAt x ie st d f k (Done.hand ie s) = none) ∧
    ¬ Done.Terminal (.active t) := by
  have live : Done.hand ie t = .active t := ite_eq_right (by rw [h.park.pc]; decide)
  have path := Done.active_run (x := x) (ie := ie) (Done.prior h.path)
  rw [live] at path
  refine ⟨path, ?_, by rw [Done.Terminal, h.park.pc]; decide⟩
  have stop : Done.drive st d f (n+1) s = none := by
    apply Classical.byContradiction
    intro more
    exact Nat.not_succ_le_self n (((Done.parked h).1 (n+1)).mp more)
  rw [Done.drive_add, Done.prior h.path, Option.bind_some, Done.drive] at stop
  have halt : Done.stepAt x ie st d f (.active t) = none := by
    rw [Done.stepAt]
    cases eq : Done.tick st d f t with
    | none => rfl
    | some u => rw [eq] at stop; contradiction
  intro k gt
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [Nat.add_assoc, Done.runAt_add, path, Option.bind_some, Done.runAt, halt]
  rfl

#print axioms forever
#print axioms stuck
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
