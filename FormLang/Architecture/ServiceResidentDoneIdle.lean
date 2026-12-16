import FormLang.Architecture.ServiceResidentDoneFailure
import FormLang.Architecture.ServiceResidentDoneParked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- A starved IRQ leaves the projection active but unable to take another step. -/
theorem stalled {ram x h s st d f n t} (a : Enroll.Started ram x st d h s)
    (p : Mask.Stuck st d f s n t) (ie : Bool) :
    launch x ie st d f (Enroll.price s.reads h + n) = some (.active t) ∧
    ¬ Terminal (.active t) ∧
    ∀ k, Enroll.price s.reads h + n < k → launch x ie st d f k = none := by
  have live : hand ie t = .active t := ite_eq_right (by rw [p.park.pc]; decide)
  have path := link (opening a ie f).1 (active_run (prior p.path))
  rw [live] at path
  refine ⟨path, by rw [Terminal, p.park.pc]; decide, ?_⟩
  have stop : drive st d f (n+1) s = none := by
    apply Classical.byContradiction
    intro more
    exact Nat.not_succ_le_self n (((parked p).1 (n+1)).mp more)
  rw [drive_add, prior p.path, Option.bind_some, drive] at stop
  have halt : stepAt x ie st d f (.active t) = none := by
    rw [stepAt]
    cases eq : tick st d f t with
    | none => rfl
    | some u => rw [eq] at stop; contradiction
  intro k gt
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [launch, Nat.add_assoc, runAt_add, path, Option.bind_some, runAt, halt]
  rfl

#print axioms stalled
end FormLang.Architecture.ServiceResidentWitnessElf.Done
