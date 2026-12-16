import FormLang.Architecture.ServiceResidentEnrollChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentWipe

/-- The scrub projection keeps the enrollment state fixed throughout execution. -/
private theorem scrub_run (x : XSt) (ie st d) (s : S) (n : Nat) (u : Scrub.S) :
    let m := ServicePilotLiveDecode.bytes (machine s)
    runAt x ie st d n (.refusal s u) =
      (Scrub.run (Scrub.ram m) (Scrub.live m) n u).map (State.refusal s) := by
  intro m
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [runAt, stepAt, Scrub.run]
    cases Scrub.step (Scrub.ram m) (Scrub.live m) u with
    | none => rfl
    | some v => exact ih v

theorem cleaned {x : XSt} {ie st d} {v : S} (pc : v.pc = 0x1003da)
    (map : ServiceResidentBus.Certified (machine v) 0x1003da false 20523) :
    let w := machine v
    let last := Scrub.final resident w.r false
    let m := ServicePilotLiveDecode.bytes w
    runAt x ie st d 20523 (hand ie v) = some (.refusal v last) ∧
      last.out = some (0xf4,0x11) ∧ Scrub.ram m last.stores = wipe resident m ∧
      Cleared (Scrub.ram m last.stores) := by
  have exec := map.steps ie
  refine ⟨?_, exec.output.2.1, exec.cleared⟩
  simp only [hand, ite_true, pc, scrub_run, exec.done, Option.map_some]

#print axioms cleaned
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
