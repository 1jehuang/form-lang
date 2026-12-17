import FormLang.Stage2.ModuleGuestSafeProgram

/-! The initial pass decides the extent of the program prefix. A system
line consumes one word per iteration. The only write before committing
the prefix is the nonempty-program flag, outside the input windows. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {d : Region} {s : St}

private def LaterRoot (d : Region) (line : Nat) := ∀ {s : St}, RootAt d s →
  line < s.regs R.line → Guard B.row s

private theorem rootNext (a : RootAt d s) (lo : s.regs R.line ≤ s.regs R.stop)
    (hi : s.regs R.stop ≤ d.last) (more : LaterRoot d (s.regs R.line)) : Guard B.next s := by
  have start := Nat.le_trans a.lo lo
  refine line_done hi d.cap a.text.localEnd (rootDone (d := d) { a with lo := start, hi := hi }) ?_
  intro lt
  exact more { a with lo := Nat.le_succ_of_le start, hi := lt } (Nat.lt_succ_of_le lo)

private theorem sys (a : RootAt d s) (lo : s.regs R.line ≤ s.regs R.stop)
    (hi : s.regs R.stop ≤ d.last) (more : LaterRoot d (s.regs R.line)) : Guard B.sys s := by
  induction fuel : s.regs R.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => rootNext a lo hi more) ?_
    intro live
    have lt : s.regs R.p < s.regs R.stop := Nat.lt_of_not_ge (of_decide_eq_false live)
    have := d.cap
    let u := setReg (setReg s R.ch (s.mem (s.regs R.p))) R.p (s.regs R.p+1)
    have space : Guard B.sys u := ih (s.regs R.stop-(s.regs R.p+1)) (by omega) a lo hi more rfl
    have token : Guard B.sys (store u 5001 1) := ih (s.regs R.stop-(s.regs R.p+1)) (by omega)
      (a.write (.inl rfl)) lo hi more rfl
    refine .assign (by mod_bounds) (.assign (by mod_bounds) (.either ⟨trivial,trivial⟩ space
      (.store (by mod_bounds) ?_)))
    iterate 10 refine .either ⟨trivial,trivial⟩ token ?_
    exact .either ⟨trivial,trivial⟩ .invalid (.either ⟨trivial,trivial⟩ .invalid (.jump token))

private theorem rootWord (a : RootAt d s) (lo : s.regs R.line ≤ s.regs R.stop)
    (hi : s.regs R.stop ≤ d.last) (more : LaterRoot d (s.regs R.line)) :
    Guard (B.first_test.drop 5) s := by
  have body : Guard B.body s := .either ⟨trivial,trivial⟩ (rootNext a lo hi more)
    (.assign trivial (.label (sys a lo hi more)))
  exact .either ⟨trivial,trivial⟩ body (.either ⟨trivial,trivial⟩ body
    (.assign trivial (.store (by mod_bounds) (.label (.yes ⟨trivial,trivial⟩ rfl
      (rootNext (a.write (.inl rfl)) lo hi more))))))

theorem rootEntry : RootEntry := by
  intro d s a
  induction fuel : d.last - s.regs R.line using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have start := Nat.le_trans (Nat.le_of_lt d.first) a.lo
    refine row a.hi d.cap a.text.localEnd
      (fun i lo hi => a.text.ascii i (Nat.le_trans start lo) hi) (rootDone a) ?_
    intro t keep lo hi _
    have root : RootAt d t := by
      unfold RootAt
      rw [keep.mem,keep.last,keep.root,keep.line,keep.mode,keep.names,keep.terms,keep.heap]
      exact a
    refine ⟨rootDeclaration root,fun _ => rootWord root lo hi ?_⟩
    intro v next adv
    rw [keep.line] at adv
    have := next.hi
    exact ih (d.last - v.regs R.line) (by omega) next rfl

end FormLang.Stage2.ModuleGuest.Safety
