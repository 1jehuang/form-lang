import Lean
import FormLang.Backend.X64Scrub

open FormLang Backend.X64 Scrub

open Lean in
run_meta do
  let proofs := #[``lowers, ``native_lowers, ``safe_run, ``simulate_prefix, ``execute,
                  ``x86_prefix, ``access, ``at_ret, ``wrapped, ``native_1024]
  for n in proofs do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unexpected dependency in {n}: {ax}"
  logInfo m!"{proofs.size} reset proofs passed transitive dependency checks"

-- Non-vacuity: two dirty pages starting at physical zero, stack above.
private def dirty : XSt := { m := {
  reg := fun q => if q = 7 then 2^44 else if q = 6 then 1024 else
    if q = 4 then X86.KBASE + 16392 else 42
  mem := fun _ => 37
  cr3 := 0
  tlb := fun _ _ => none
  btb := fun _ => none
  specCtrl := 0 } }

private theorem entry : Entry dirty (2^44) 1024 := by
  constructor
  · decide
  · rfl
  · rfl
  · intro r q _
    simp [dirty, XSt.r, X86.KBASE]
    repeat' split
    all_goals decide
  · intro j _; change 37 < W; decide
  · constructor
    · decide
    · intro i hi
      change X86.KBASE ≤ 0 + 8*(2^44+i) ∧ 0 + 8*(2^44+i) < W ∧
        ¬ frame (X86.KBASE + 16392) (0 + 8*(2^44+i) - X86.KBASE)
      simp [frame,X86.KBASE]; omega
  · decide

example : ∃ v, XSteps reset 0 dirty 28 v 11283 ∧ v.m.mem 0 = 0 ∧
    v.m.mem 8184 = 0 ∧ v.m.mem 8192 = 37 := by
  obtain ⟨v,x,_,h,z⟩ := native_1024 entry
  refine ⟨v,x,z 0 (by decide),z 1023 (by decide),?_⟩
  have win : Win (wEnv 0 dirty) (2^44+1024) := by
    change X86.KBASE ≤ 0 + 8*(2^44+1024) ∧ 0 + 8*(2^44+1024) < W ∧
      ¬ frame (X86.KBASE + 16392) (0 + 8*(2^44+1024) - X86.KBASE)
    unfold frame; decide
  have eq := h.2.2.2.2 _ win
  rw [ite_eq_right (by omega)] at eq
  exact eq
