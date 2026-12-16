import FormLang.Architecture.ServiceResidentDoneChain
import FormLang.Architecture.ServiceResidentDoneCertified

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResidentWipe

/-- The scrub projection keeps the return state fixed throughout execution. -/
theorem scrub_run (x : XSt) (ie st d f) (s : S) (n : Nat) (u : Scrub.S) :
    let m := ServicePilotLiveDecode.bytes (machine s)
    runAt x ie st d f n (.scrub s u) =
      (Scrub.run (Scrub.ram m) (Scrub.live m) n u).map (State.scrub s) := by
  intro m
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [runAt, stepAt, Scrub.run]
    cases Scrub.step (Scrub.ram m) (Scrub.live m) u with
    | none => rfl
    | some v => exact ih v

theorem cleaned {x : XSt} {ie st d f ok} {s : S} (pc : s.pc = 0x1003da)
    (map : ServiceResidentBus.Certified (machine s) 0x1003da ok (Scrub.cost ok)) :
    let w := machine s
    let last := Scrub.final resident w.r ok
    let m := ServicePilotLiveDecode.bytes w
    runAt x ie st d f (Scrub.cost ok) (hand ie s) = some (.scrub s last) ∧
      last.out = some (0xf4,Scrub.codeFor ok) ∧ Scrub.ram m last.stores = wipe resident m ∧
      Cleared (Scrub.ram m last.stores) := by
  have exec := map.steps ie
  refine ⟨?_, exec.output.2.1, exec.cleared⟩
  simp only [hand, ite_true, pc, scrub_run, exec.done, Option.map_some]

#print axioms scrub_run
#print axioms cleaned
end FormLang.Architecture.ServiceResidentWitnessElf.Done
