import FormLang.Stage2.ModuleGuestSafeKeyword
import FormLang.Stage2.ModuleGuestSafeTerm

/-! Searching for a rule can revisit a candidate keyword, but an unrecognized
rule resumes the search at its own `by`, strictly past the last candidate.
Only keywords starting inside a statement can take the rule dispatch. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {r : Row} {src s : St} {after start : Nat}

private def Resume (r : Row) (after : Nat) := ∀ {s : St}, OK r (s.regs R.target) s →
  Ready r s → r.line ≤ s.regs R.target → s.regs R.target ≤ s.regs R.p → after < s.regs R.p →
  s.regs R.p < r.stop → Guard B.by s

private theorem rule (ok : OK r (s.regs R.target) s) (head : Ready r s)
    (lo : r.line ≤ s.regs R.target) (mid : s.regs R.target ≤ after)
    (adv : after < s.regs R.split) (pos : s.regs R.split ≤ s.regs R.p)
    (hi : s.regs R.split < r.stop) (tail : Next r) (more : Resume r after) : Guard B.rule s := by
  have live : s.regs R.target < r.stop := by omega
  have le : s.regs R.target ≤ s.regs R.split := by omega
  exact .either ⟨trivial,trivial⟩ (terms (ok.mono (Nat.le_of_lt live)) head tail)
    (.either ⟨trivial,trivial⟩ (affine ok head lo live tail)
      (.either ⟨trivial,trivial⟩ (logic ok head lo pos tail)
        (.assign trivial (.jump (more ok head lo le adv hi)))))

private theorem rule_dispatch (ok : OK r (src.regs R.target) src) (head : Ready r src)
    (lo : r.line ≤ src.regs R.target) (mid : src.regs R.target ≤ after)
    (adv : after < src.regs R.split) (pos : src.regs R.split ≤ start) (hi : start < r.stop)
    (tail : Next r) (more : Resume r after) : Dispatch src start r.stop := by
  intro s keep first last cur _
  have line := ok.line
  have ne : s.regs R.start ≠ s.regs R.line := by rw [first,keep.line]; omega
  refine .yes ⟨trivial,trivial⟩ (decide_eq_true ne) (rule ?_ ?_ ?_ ?_ ?_ ?_ ?_ tail more)
  · unfold OK
    rw [keep.target,keep.mem,keep.heap,keep.names,keep.terms,keep.out,keep.line,last,keep.mode,
      ← ok.stop]
    exact ok
  · unfold Ready
    rw [keep.mem,keep.heap,keep.name,keep.names,keep.terms]
    exact head
  · rwa [keep.target]
  · rwa [keep.target]
  · rwa [keep.split]
  · rw [keep.split]; omega
  · rw [keep.split]; omega

private theorem rule_space (ok : OK r (s.regs R.target) s) (head : Ready r s)
    (lo : r.line ≤ s.regs R.target) (mid : s.regs R.target ≤ after)
    (adv : after < s.regs R.split) (pos : s.regs R.split ≤ s.regs R.p)
    (hi : s.regs R.p < r.stop) (tail : Next r) (more : Resume r after) : Guard B.rule_space s := by
  induction fuel : r.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := r.cap
    refine .assign (by mod_bounds) (.branch ⟨trivial,trivial⟩ (fun _ => .invalid) ?_)
    intro live
    have lt : s.regs R.p+1 < s.regs R.stop := Nat.lt_of_not_ge (of_decide_eq_false live)
    rw [ok.stop] at lt
    have step := Nat.le_succ_of_le pos
    refine .either (by mod_bounds) ?_ (.jump (keyword (start := s.regs R.p+1) (Stable.refl s)
      rfl ok.stop (Nat.le_of_lt lt) r.cap ?_ (rule_dispatch ok head lo mid adv step lt tail more)))
    · exact ih (r.stop - (s.regs R.p+1)) (by omega) (s := setReg s R.p (s.regs R.p+1))
        ok head lo mid adv step lt rfl
    · intro i left right
      exact ok.ascii (by omega) right

private theorem search (ok : OK r (s.regs R.target) s) (head : Ready r s)
    (lo : r.line ≤ s.regs R.target) (pos : s.regs R.target ≤ s.regs R.p)
    (hi : s.regs R.p < r.stop) (tail : Next r) : Guard B.by s := by
  induction fuel : r.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := r.cap
    refine .assign (by mod_bounds) (.branch (by mod_bounds) (fun _ => .invalid) ?_)
    intro live
    have lt : s.regs R.p+1+3 < s.regs R.stop := Nat.lt_of_not_ge (of_decide_eq_false live)
    rw [ok.stop] at lt
    have more : Resume r (s.regs R.p) := by
      intro t frame ready low mid adv high
      exact ih (r.stop - t.regs R.p) (by omega) frame ready low mid high rfl
    let t := setReg s R.p (s.regs R.p+1)
    have next : Guard B.by t := more ok head lo (Nat.le_succ_of_le pos)
      (Nat.lt_succ_self _) (show s.regs R.p+1 < r.stop by omega)
    have hit : Guard B.marker t := by
      have past : s.regs R.p+1+2 < r.stop := by omega
      exact .assign trivial (.assign (by unfold t; mod_bounds) (.label (rule_space ok head lo pos
        (Nat.lt_succ_self _) (Nat.le_add_right _ 2) past tail more)))
    iterate 3 refine .either (by mod_bounds) next ?_
    exact .either (by mod_bounds) hit (.either (by mod_bounds) next (.label hit))

private theorem statement_space (ok : OK r (s.regs R.p) s) (head : Ready r s)
    (lo : r.line ≤ s.regs R.p) (tail : Next r) : Guard B.statement_space s := by
  induction fuel : r.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => .invalid) ?_
    intro live
    have lt : s.regs R.p < s.regs R.stop := Nat.lt_of_not_ge (of_decide_eq_false live)
    rw [ok.stop] at lt
    have := r.cap
    refine .either (by mod_bounds) (.assign trivial (.label (search ok head lo (Nat.le_refl _)
      lt tail))) (.assign (by mod_bounds) (.jump ?_))
    exact ih (r.stop - (s.regs R.p+1)) (by omega) (ok.mono (Nat.le_succ _)) head
      (Nat.le_succ_of_le lo) rfl

theorem classify (ok : OK r (s.regs R.p) s) (head : Ready r s)
    (lo : r.line ≤ s.regs R.p) (hi : s.regs R.p < r.stop) (tail : Next r) : Guard B.classify s := by
  have := r.cap
  exact .either ⟨trivial,trivial⟩ (terms (ok.mono (Nat.le_of_lt hi)) head tail)
    (.assign (by mod_bounds) (.label (statement_space (ok.mono (Nat.le_succ _)) head
      (Nat.le_succ_of_le lo) tail)))

end FormLang.Stage2.ModuleGuest.Safety
