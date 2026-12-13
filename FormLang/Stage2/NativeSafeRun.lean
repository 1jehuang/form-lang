import FormLang.Backend.Rv64Execution

/-! Finite certificates for the RV64 backend's dynamic safety premise. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64

/-- In a deterministic machine every path is a prefix of a halted run. -/
theorem safe_of_halted_run {C N a s b t c n} (h : SRun C N a s b t c n)
    (halt : fetch C b = none) : ReachableSafe C N a s := by
  induction h with
  | refl =>
    intro pc u cost i path hi
    cases path with
    | refl => rw [halt] at hi; contradiction
    | step hf _ _ => rw [halt] at hf; contradiction
  | step hf hs safe _ ih =>
    intro pc u cost i path hi
    cases path with
    | refl =>
      cases Option.some.inj (hf.symm.trans hi)
      exact safe
    | step hf' hs' tail =>
      cases Option.some.inj (hf.symm.trans hf')
      cases hs.symm.trans hs'
      exact ih halt tail hi

private def safeDec (N : Nat) (i : Instr) (s : MSt) : Decidable (Safe N i s) := by
  cases i with
  | basic b => cases b <;> unfold Safe <;> infer_instance
  | _ => unfold Safe; infer_instance

/-- Fuel counts Form instructions, not expanded RV64 instructions. Exhaustion
is not a certificate unless the machine has already stopped fetching. -/
def checkSafeRun (C : List Instr) (N : Nat) : Nat → Int → MSt → Bool
  | 0, pc, _ => (fetch C pc).isNone
  | fuel + 1, pc, s =>
    match fetch C pc with
    | none => true
    | some i =>
      let next := stepI i pc s
      @decide _ (safeDec N i s) && checkSafeRun C N fuel next.1 next.2.1

theorem checkSafeRun_run {C N fuel pc s} (h : checkSafeRun C N fuel pc s = true) :
    ∃ b t c n, SRun C N pc s b t c n ∧ fetch C b = none := by
  induction fuel generalizing pc s with
  | zero => exact ⟨_, _, _, _, .refl, by simpa [checkSafeRun] using h⟩
  | succ fuel ih =>
    rw [checkSafeRun] at h
    cases hf : fetch C pc with
    | none => exact ⟨_, _, _, _, .refl, hf⟩
    | some i =>
      rw [hf] at h
      letI := safeDec N i s
      obtain ⟨safe, rest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨b,t,c,n,run,halt⟩ := ih rest
      exact ⟨b,t,_,_,.step hf rfl (of_decide_eq_true safe) run, halt⟩

theorem checkSafeRun_sound {C N fuel pc s} (h : checkSafeRun C N fuel pc s = true) :
    ReachableSafe C N pc s := by
  obtain ⟨_,_,_,_,run,halt⟩ := checkSafeRun_run h
  exact safe_of_halted_run run halt

end FormLang.Stage2.NativeBootstrap
