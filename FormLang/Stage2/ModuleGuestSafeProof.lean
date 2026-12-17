import FormLang.Stage2.ModuleGuestSafePremise
import FormLang.Stage2.ModuleGuestSafeGoal

/-! The prefix recognizer either binds the current proof suffix as tactics
or consumes a complete `use` directive. New nodes charged during operand
lookup use only input to the right of the statement's own name. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {r : Row} {s : St}

private theorem prefixGuard (ok : OK r (s.regs R.p) s) (work : Work r s)
    (lo : r.line ≤ s.regs R.p) (hi : s.regs R.p < r.stop) (tail : Next r)
    (more : More r (s.regs R.p)) : Guard B.prefix s := by
  have := r.cap
  have done : Guard B.goal (setReg s R.proof (s.regs R.p)) :=
    goal (ok.mono (Nat.le_of_lt hi)) work.own work.lt work.hi hi work.used work.base tail
  refine .assign trivial (.branch (by mod_bounds) (fun _ => done) ?_)
  intro size
  have lt : s.regs R.p+3 < s.regs R.stop := Nat.lt_of_not_ge (of_decide_eq_false size)
  have := ok.stop
  iterate 4 refine .either (by mod_bounds) done ?_
  refine .assign (by mod_bounds) (.assign trivial (.jump ?_))
  have pos : r.line ≤ s.regs R.p+3 := by omega
  have adv : s.regs R.p ≤ s.regs R.p+3 := by omega
  let arg := setReg (setReg (setReg s R.proof (s.regs R.p)) R.p (s.regs R.p+3)) R.arg 1
  exact name_space pos (ok.mono adv) (dependency (src := arg) (show 1 ≠ 0 by decide) work adv more)

private theorem proof_space (ok : OK r (s.regs R.p) s) (work : Work r s)
    (lo : r.line ≤ s.regs R.p) (hi : s.regs R.p ≤ r.stop) (tail : Next r) :
    Guard B.proof_space s := by
  induction fuel : r.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => .invalid) ?_
    intro live
    have lt : s.regs R.p < s.regs R.stop := Nat.lt_of_not_ge (of_decide_eq_false live)
    have := ok.stop
    have := r.cap
    have more : More r (s.regs R.p) := by
      intro t f w adv bound
      exact ih (r.stop - t.regs R.p) (by omega) f w (by omega) bound rfl
    have past : s.regs R.p+1 ≤ r.stop := by omega
    exact .either (by mod_bounds) (prefixGuard ok work lo past tail more)
      (.assign (by mod_bounds) (.jump (more (ok.mono (Nat.le_succ _)) work
        (Nat.lt_succ_self _) past)))

theorem uses_start (ok : OK r (s.regs R.target) s)
    (own : Node (s.regs R.heap) (s.regs R.name)) (lo : r.line ≤ s.regs R.target)
    (lt : s.regs R.target < s.regs R.split) (mid : s.regs R.split ≤ s.regs R.proof)
    (hi : s.regs R.proof < r.stop) (tail : Next r) : Guard B.uses_start s := by
  have := r.cap
  have limit : s.regs R.split - s.regs R.target ≤ 9286433 := by omega
  have paid : s.regs R.target ≤ s.regs R.proof := by omega
  have line : r.line ≤ s.regs R.proof := by omega
  have bound : s.regs R.split ≤ r.stop := by omega
  refine .assign trivial (.assign ⟨trivial,trivial⟩ (.store (by mod_bounds)
    (.assign trivial (.label ?_))))
  exact proof_space ((ok.mono paid).scratch (i := 5005) (by decide))
    ⟨own,lt,bound,limit,show 0 < 8192 by decide,ok.out.2⟩ line (Nat.le_of_lt hi) tail

end FormLang.Stage2.ModuleGuest.Safety
