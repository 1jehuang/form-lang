import FormLang.Stage2.ModuleGuestSafeSection

/-! The program prefix fits even at the larger of the two input placements.
Copying it leaves the validated text, initial null link and empty buffers
intact. The import pass starts with no allocated nodes or charged rows. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {d : Region} {s : St} {m : Mem} {last root line mode names terms heap i v o : Nat}

theorem Root.write (a : Root d m last root line mode names terms heap)
    (pos : i = 5001 ∨ i = 5002 ∨ 1048576 ≤ i ∧ i < 2097152) :
    Root d (Isa.upd m i v) last root line mode names terms heap := by
  refine { a with text := a.text.preserve ?_, null := ?_, start := ?_, count := ?_ }
  · intro j lo hi
    have := d.floor
    have := d.away
    exact ite_eq_right (by omega)
  · rw [Isa.upd,ite_eq_right (by omega)]; exact a.null
  · rw [Isa.upd,ite_eq_right (by omega)]; exact a.start
  · rw [Isa.upd,ite_eq_right (by omega)]; exact a.count

private theorem Root.pass (a : Root d m last root line mode names terms heap)
    (saved : m 5002 = line) (out : 1048576 ≤ o ∧ o ≤ 2097152) :
    Pass d d.base m heap names terms o := by
  rw [a.empty,a.ns,a.ts]
  refine ⟨a.text,by rw [saved]; exact ⟨a.lo,a.hi⟩,Forest.empty a.null,?_,out⟩
  rw [a.count]
  constructor <;> omega

private theorem imported (a : RootAt d s) (lo : 1048576 ≤ s.regs R.out)
    (hi : s.regs R.out < 2097152) : Guard B.imported s := by
  have stored := (a.write (i := s.regs R.out) (v := 0) (.inr (.inr ⟨lo,hi⟩))).write
    (i := 5002) (v := s.regs R.line) (.inr (.inl rfl))
  have out : 1048576 ≤ s.regs R.out+1 ∧ s.regs R.out+1 ≤ 2097152 := by omega
  exact .store (by mod_bounds) (.assign (by mod_bounds) (.store (by mod_bounds)
    (.assign (by mod_bounds) (.assign trivial (.jump (sections (stored.pass rfl out)
      stored.start rfl))))))

private theorem copy_code (a : RootAt d s) (pos : s.regs R.p ≤ s.regs R.cut)
    (hi : s.regs R.cut ≤ d.last) (lo : 1048576 ≤ s.regs R.out)
    (room : s.regs R.out + (s.regs R.cut-s.regs R.p) < 2097152) : Guard B.copy_code s := by
  induction fuel : s.regs R.cut - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := d.cap
    have fits : s.regs R.out < 2097152 := by omega
    refine .branch ⟨trivial,trivial⟩ (fun _ => imported a lo fits) ?_
    intro live
    have ne : s.regs R.p ≠ s.regs R.cut := of_decide_eq_false live
    have next : s.regs R.p+1 ≤ s.regs R.cut := by omega
    have cost : s.regs R.out+1 + (s.regs R.cut-(s.regs R.p+1)) < 2097152 := by omega
    refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds) (.jump ?_)))
    exact ih (s.regs R.cut-(s.regs R.p+1)) (by omega) (a.write (.inr (.inr ⟨lo,fits⟩)))
      next hi (Nat.le_succ_of_le lo) cost rfl

private theorem program (a : RootAt d s) (lo : d.root ≤ s.regs R.cut)
    (hi : s.regs R.cut ≤ d.last) : Guard B.program s := by
  have := a.beginAt
  have := d.first
  have := d.width
  have pos : s.regs R.root ≤ s.regs R.cut := by omega
  have room : 1048577 + (s.regs R.cut-s.regs R.root) < 2097152 := by omega
  have copy : Guard B.copy_program s :=
    .store (by mod_bounds) (.assign trivial (.assign trivial (.label (copy_code
      (a.write (i := 1048576) (.inr (.inr (by decide)))) pos hi (Nat.le_succ 1048576) room))))
  exact .either ⟨trivial,trivial⟩ copy (.either (by mod_bounds) .invalid (.label copy))

/-- No declarations in the remaining local text: the prefix ends at the
validated terminal NUL, not one character before it. -/
theorem rootDone (a : RootAt d s) : Guard B.section_done s := by
  have := a.phase
  have := a.stop
  have := d.second
  exact .no ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.mode ≠ 1 by omega))
    (.no ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.mode ≠ 2 by omega))
      (.assign trivial (.jump (program a (show d.root ≤ s.regs R.end by omega)
        (Nat.le_of_eq a.stop)))))

/-- With declarations, exclude the preceding LF only when a prefix exists. -/
theorem rootDeclaration (a : RootAt d s) : Guard B.declaration s := by
  refine .no ⟨trivial,trivial⟩ (decide_eq_false (fun ne => ne a.phase))
    (.assign trivial (.branch ⟨trivial,trivial⟩ (fun _ => program a a.lo a.hi) ?_))
  intro diff
  have ne : s.regs R.line ≠ s.regs R.root := of_decide_eq_false diff
  have := a.beginAt
  have := a.lo
  have := a.hi
  exact .assign ⟨trivial,trivial⟩ (.label (program a (show d.root ≤ s.regs R.line-1 by omega)
    (show s.regs R.line-1 ≤ d.last by omega)))

end FormLang.Stage2.ModuleGuest.Safety
