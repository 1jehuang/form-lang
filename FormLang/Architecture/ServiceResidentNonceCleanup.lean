import FormLang.Architecture.ServiceResidentNonceChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServiceResidentWipe

/-- The scrub projection keeps the returned state fixed throughout execution. -/
private theorem scrub_run (x : Backend.X64.XSt) (ie st d p) (s : S) (n : Nat) (u : Scrub.S) :
    let m := ServicePilotLiveDecode.bytes (returned x p s)
    runAt x ie st d n (.refusal p s u) =
      (Scrub.run (Scrub.ram m) (Scrub.live m) n u).map (State.refusal p s) := by
  intro m
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [runAt, stepAt, Scrub.run]
    cases Scrub.step (Scrub.ram m) (Scrub.live m) u with
    | none => rfl
    | some v => exact ih v

theorem cleaned {x : Backend.X64.XSt} {ie st d p} {v : S} (pc : v.pc = 0x1003da)
    (map : ServiceResidentBus.Certified (returned x p v) 0x1003da false 20523) :
    let w := returned x p v
    let last := Scrub.final resident w.r false
    let m := ServicePilotLiveDecode.bytes w
    runAt x ie st d 20523 (hand x ie p v) = some (.refusal p v last) ∧
      last.out = some (0xf4,0x11) ∧ Scrub.ram m last.stores = wipe resident m ∧
      Cleared (Scrub.ram m last.stores) := by
  have exec := map.steps ie
  refine ⟨?_, exec.output.2.1, exec.cleared⟩
  simp only [hand, ite_true, pc, scrub_run, exec.done, Option.map_some]

#print axioms cleaned
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
