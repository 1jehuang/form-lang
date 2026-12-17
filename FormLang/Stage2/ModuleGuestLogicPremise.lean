import FormLang.Stage2.ModuleGuestLogicPrefix

/-! Execute a successful `dependency`. The original statement is read at
the two offsets supplied by the earlier trie node. Only its raw length is
charged to `cut`, but the output reservation also includes `(...) -> `. -/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t u : St} {g rest : Cells}

private def measured (s : St) : St :=
  let a := s.mem (s.regs R.node + 4)
  let b := s.mem (s.regs R.node + 5)
  setReg (setReg (setReg s R.start a) R.link b) R.cut (s.regs R.cut + b - a)

private def opened (s : St) : St := Output.put (measured s) 40

private theorem opening (hit : Used g rest u s) (arg : s.regs R.arg = 1)
    (size : s.regs R.cut + g.length ≤ 131072) (room : s.regs R.out + g.length + 6 ≤ 2097152) :
    Run B.punctuation s B.premise (opened s) := by
  have start := hit.start
  have link := hit.link
  have present : s.mem (s.regs R.node + 4) ≠ 0 := by omega
  have fits : ¬s.regs R.cut + s.mem (s.regs R.node + 5) - s.mem (s.regs R.node + 4) > 131072 := by
    omega
  have total : ¬s.regs R.out + s.mem (s.regs R.node + 5) - s.mem (s.regs R.node + 4) + 6 > 2097152 := by
    omega
  refine .yes (decide_eq_true (show s.regs R.arg ≠ 0 by omega))
    (.no (decide_eq_false (not_not_intro hit.punct)) ?_)
  exact .assign (.no (decide_eq_false present) (.assign (.assign
    (.no (decide_eq_false fits) (.no (decide_eq_false total) (.store (.assign (.label .refl))))))))

private def counted (s : St) : St :=
  let a := burst s (s.regs R.out) [41,32,45,62,32]
  setReg (setReg a R.out (s.regs R.out + 5)) R.uses (s.regs R.uses + 1)

private def closed (s : St) : St := setReg (counted s) R.p (s.regs R.p + 1)

private theorem closing (count : s.regs R.uses + 1 < 8192) :
    Run B.premise_end s B.proof_space (closed s) :=
  .store (.store (.store (.store (.store (.assign (.assign
    (.no (decide_eq_false (Nat.not_le_of_gt count)) (.assign (.jump .refl)))))))))

private theorem write_open (s : St) : Emit s (opened s) [40] :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,Wrote.one rfl,rfl⟩

private theorem write_close (s : St) : Emit s (closed s) [41,32,45,62,32] := by
  have wr := wrote_burst s (s.regs R.out) [41,32,45,62,32]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨wr.data,wr.frame⟩,rfl⟩

private theorem copy_premise (hit : Used g rest u s) (lo : 1048576 ≤ s.regs R.out)
    (room : s.regs R.out + g.length + 6 ≤ 2097152) :
    ∃ t, Copy.Done .premise g (opened s) t := by
  have beginAt := hit.start
  have data := (write_open s).keep hit.goal beginAt
    (by change s.regs R.out + 1 ≤ 2097152; omega)
  exact Copy.run .premise (s := opened s) data hit.nonempty hit.link.symm
    (by change 5004 < s.regs R.out + 1; omega)
    (by change s.regs R.out + 1 + g.length ≤ s.mem (s.regs R.node + 4); omega)
    (by intro h; contradiction)

private theorem emitted (cp : Copy.Done .premise g (opened s) t) : Emit s (closed t) (premise g) := by
  have mid : Emit (opened s) t g := by
    refine ⟨?_,cp.wrote,cp.dest⟩
    constructor <;> exact cp.regs _ (by decide) (by decide)
  exact (write_open s).append (mid.append (write_close t))

private theorem too_large (hit : Used g rest u s) (arg : s.regs R.arg = 1)
    (bad : ¬ (s.regs R.cut + g.length ≤ 131072 ∧ s.regs R.out + g.length + 6 ≤ 2097152)) :
    Run B.punctuation s B.bounds (measured s) := by
  have start := hit.start
  have link := hit.link
  have present : s.mem (s.regs R.node + 4) ≠ 0 := by omega
  refine .yes (decide_eq_true (show s.regs R.arg ≠ 0 by omega))
    (.no (decide_eq_false (not_not_intro hit.punct)) (.assign (.no (decide_eq_false present)
      (.assign (.assign ?_)))))
  by_cases over : s.regs R.cut + s.mem (s.regs R.node + 5) - s.mem (s.regs R.node + 4) > 131072
  · exact .yes (decide_eq_true over) .refl
  have total : s.regs R.out + s.mem (s.regs R.node + 5) - s.mem (s.regs R.node + 4) + 6 > 2097152 := by
    omega
  exact .no (decide_eq_false over) (.yes (decide_eq_true total) .refl)

/-- The use count is checked *after* the entire premise has been emitted,
whereas the two length checks precede even the opening parenthesis. -/
theorem premise_overflow (hit : Used g rest u s) (arg : s.regs R.arg = 1)
    (lo : 1048576 ≤ s.regs R.out) (bad : ¬ (s.regs R.cut + g.length ≤ 131072 ∧
      s.regs R.out + g.length + 6 ≤ 2097152 ∧ s.regs R.uses + 1 < 8192)) :
    ∃ t, Run B.punctuation s B.bounds t ∧ ∀ k, k < s.regs R.out → t.mem k = s.mem k := by
  by_cases fits : s.regs R.cut + g.length ≤ 131072 ∧ s.regs R.out + g.length + 6 ≤ 2097152
  · obtain ⟨t,cp⟩ := copy_premise hit lo fits.2
    have uses : t.regs R.uses = s.regs R.uses := cp.regs _ (by decide) (by decide)
    have full : t.regs R.uses + 1 ≥ 8192 := by omega
    have stop : Run B.premise_end t B.bounds (counted t) :=
      .store (.store (.store (.store (.store (.assign (.assign (.yes (decide_eq_true full) .refl)))))))
    exact ⟨counted t,(opening hit arg fits.1 fits.2).trans (cp.run.trans stop),
      fun k lt => (emitted cp).wrote.frame k (.inl lt)⟩
  exact ⟨measured s,too_large hit arg fits,fun _ _ => rfl⟩

structure Printed (g : Cells) (s t : St) : Prop where
  run : Run B.punctuation s B.proof_space t
  emit : Emit s t (premise g)
  cut : t.regs R.cut = s.regs R.cut + g.length
  uses : t.regs R.uses = s.regs R.uses + 1
  p : t.regs R.p = s.regs R.p + 1

theorem print_premise (hit : Used g rest u s) (arg : s.regs R.arg = 1)
    (size : s.regs R.cut + g.length ≤ 131072) (count : s.regs R.uses + 1 < 8192)
    (lo : 1048576 ≤ s.regs R.out) (room : s.regs R.out + g.length + 6 ≤ 2097152) :
    ∃ t, Printed g s t := by
  obtain ⟨t,cp⟩ := copy_premise hit lo room
  have uses : t.regs R.uses = s.regs R.uses := cp.regs _ (by decide) (by decide)
  have pos : t.regs R.p = s.regs R.p := cp.regs _ (by decide) (by decide)
  have cut : t.regs R.cut = s.regs R.cut + s.mem (s.regs R.node + 5) - s.mem (s.regs R.node + 4) :=
    cp.regs _ (by decide) (by decide)
  have path := (opening hit arg size room).trans (cp.run.trans (closing (s := t) (by rwa [uses])))
  refine ⟨closed t,path,emitted cp,?_,congrArg Nat.succ uses,congrArg Nat.succ pos⟩
  change t.regs R.cut = _
  rw [cut,hit.link]; omega

theorem premise_length (g : Cells) : (premise g).length = g.length + 6 := by
  rw [premise,List.length_cons,List.length_append]; rfl

end FormLang.Stage2.ModuleGuest.Expansion
