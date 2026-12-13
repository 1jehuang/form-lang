import FormLang.Stage2.NativeFixedPoint
import FormLang.Design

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

/-- The retired Form instruction count suffices, including all loop visits. -/
theorem checkSafeRun_complete {C N a s b t c n} (h : SRun C N a s b t c n)
    (halt : fetch C b = none) : checkSafeRun C N (c.get .instr) a s = true := by
  induction h with
  | refl => simp [checkSafeRun, halt]
  | @step pc st i pc' st' cost _ _ _ _ hf hs safe _ ih =>
    have one := stepI_instr i pc st
    rw [hs] at one
    change cost.get .instr = 1 at one
    letI := safeDec N i st
    rw [Cost.add_get, one, Nat.add_comm, checkSafeRun, hf]
    simp only [hs, decide_eq_true safe, Bool.true_and]
    exact ih halt

/-- For self-compilation, termination already follows from `self_compile`.
The finite check is therefore equivalent to the backend safety premise. -/
theorem self_safe_iff {s : MSt} {N : Nat}
    (input : SelfHost.At s.mem Front.TXT (selfText ++ [0])) :
    ReachableSafe seedCode N 0 s ↔ ∃ fuel, checkSafeRun seedCode N fuel 0 s = true := by
  constructor
  · intro safe
    obtain ⟨_, _, _, _, _, _, run, _, _⟩ := self_compile input
    obtain ⟨_, trace⟩ := SRun.of_fetched run safe
    exact ⟨_, checkSafeRun_complete trace (fetch_end seedCode)⟩
  · rintro ⟨_, h⟩
    exact checkSafeRun_sound h

end FormLang.Stage2.NativeBootstrap
