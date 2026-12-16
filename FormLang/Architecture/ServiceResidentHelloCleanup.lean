import FormLang.Architecture.ServiceResidentHelloChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServiceResidentWipe

/-- The scrub projection keeps the returned state fixed throughout execution. -/
private theorem scrub_run (x : Backend.X64.XSt) (ie st p) (s : S) (n : Nat) (u : Scrub.S) :
    let m := ServicePilotLiveDecode.bytes (returned x p s)
    runAt x ie st n (.scrub p s u) =
      (Scrub.run (Scrub.ram m) (Scrub.live m) n u).map (State.scrub p s) := by
  intro m
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [runAt, stepAt, Scrub.run]
    cases Scrub.step (Scrub.ram m) (Scrub.live m) u with
    | none => rfl
    | some v => exact ih v

theorem cleaned {x : Backend.X64.XSt} {ie st p} {s : S} (pc : s.pc = 0x1003da)
    (map : ServiceResidentBus.Certified (returned x p s) 0x1003da false 20523) :
    let w := returned x p s
    let v := Scrub.final resident w.r false
    let m := ServicePilotLiveDecode.bytes w
    runAt x ie st 20523 (hand x ie p s) = some (.scrub p s v) ∧
      v.out = some (0xf4,0x11) ∧ Scrub.ram m v.stores = wipe resident m ∧
      Cleared (Scrub.ram m v.stores) := by
  have exec := map.steps ie
  refine ⟨?_, exec.output.2.1, exec.cleared⟩
  simp only [hand, ite_true, pc, scrub_run, exec.done, Option.map_some]

#print axioms cleaned
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
