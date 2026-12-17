import FormLang.Stage2.ModuleGuestSafeFrame

/-! The checked `link` value budgets every trailing byte of a logic job.
Its strict upper bound reserves a final NUL, after the statement, LF, six
bytes for each `intro;` and the nonempty tactics. Affine payloads enter the
same final copy loop under the earlier `job` check. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {r : Row} {s : St}

theorem payload (ok : OK r r.stop s) (pos : s.regs R.p < r.stop)
    (room : s.regs R.out + (r.stop-s.regs R.p) + 1 ≤ 2097152) (tail : Next r) :
    Guard B.payload s := by
  induction fuel : r.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := ok.stop
    have := r.cap
    refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds) ?_))
    refine .branch ⟨trivial,trivial⟩ ?_ ?_
    · intro more
      mod_test more
      have cost : s.regs R.out+1 + (r.stop-(s.regs R.p+1)) + 1 ≤ 2097152 := by omega
      exact ih (r.stop - (s.regs R.p+1)) (by omega) (ok.send (by omega))
        (show s.regs R.p+1 < r.stop by omega) cost rfl
    · exact fun _ => .store (by mod_bounds) (.assign (by mod_bounds)
        (.jump (tail ((ok.send (by omega)).send (by omega)))))

private theorem introduce (ok : OK r r.stop s) (proof : s.regs R.proof < r.stop)
    (room : s.regs R.out + 6*s.regs R.uses + (r.stop-s.regs R.proof) + 1 ≤ 2097152)
    (tail : Next r) : Guard B.introduce s := by
  induction fuel : s.regs R.uses using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ ?_ ?_
    · have cost : s.regs R.out + (r.stop-s.regs R.proof) + 1 ≤ 2097152 := by omega
      exact fun _ => .assign trivial (.label (payload ok proof cost tail))
    · intro more
      mod_test more
      have cost : s.regs R.out+6 + 6*(s.regs R.uses-1) + (r.stop-s.regs R.proof) + 1 ≤
          2097152 := by omega
      iterate 6 refine .store (by mod_bounds) ?_
      refine .assign (by mod_bounds) (.assign ⟨trivial,trivial⟩ (.jump ?_))
      refine ih (s.regs R.uses-1) (by omega) ?_ proof cost rfl
      exact (((((ok.send (by omega)).send (by omega)).send (by omega)).send (by omega)).send
        (by omega)).send (by omega)

private theorem copy_goal (ok : OK r r.stop s) (pos : s.regs R.p < s.regs R.split)
    (hi : s.regs R.split ≤ r.stop) (proof : s.regs R.proof < r.stop)
    (room : s.regs R.out + (s.regs R.split-s.regs R.p) + 6*s.regs R.uses +
      (r.stop-s.regs R.proof) + 2 ≤ 2097152) (tail : Next r) : Guard B.copy_goal s := by
  induction fuel : s.regs R.split - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := r.cap
    refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds) ?_))
    refine .branch ⟨trivial,trivial⟩ ?_ ?_
    · intro more
      mod_test more
      have cost : s.regs R.out+1 + (s.regs R.split-(s.regs R.p+1)) + 6*s.regs R.uses +
          (r.stop-s.regs R.proof) + 2 ≤ 2097152 := by omega
      exact ih (s.regs R.split - (s.regs R.p+1)) (by omega) (ok.send (by omega))
        more hi proof cost rfl
    · have cost : s.regs R.out+2 + 6*s.regs R.uses + (r.stop-s.regs R.proof) + 1 ≤
          2097152 := by omega
      exact fun _ => .store (by mod_bounds) (.assign (by mod_bounds)
        (.label (introduce ((ok.send (by omega)).send (by omega)) proof cost tail)))

/-- Only a live node can become a premise, and only a nonempty bounded
interval is published in its last two cells. -/
theorem goal (ok : OK r r.stop s) (own : Node (s.regs R.heap) (s.regs R.name))
    (lt : s.regs R.target < s.regs R.split) (hi : s.regs R.split ≤ r.stop)
    (proof : s.regs R.proof < r.stop) (used : s.regs R.uses < 8192)
    (base : s.mem 5005 ≤ 2097152) (tail : Next r) : Guard B.goal s := by
  have := r.cap
  have := ok.limit (Nat.le_refl _)
  have := own.1
  have := own.2.1
  have := ok.out
  have := ok.stop
  have left : s.regs R.name+4 ≠ 5005 := by omega
  have right : s.regs R.name+5 ≠ 5005 := by omega
  let m := Isa.upd (Isa.upd s.mem (s.regs R.name+4) (s.regs R.target))
      (s.regs R.name+5) (s.regs R.split)
  have saved : m 5005 ≤ 2097152 := by
    unfold m
    rw [Isa.upd,ite_eq_right (Ne.symm right),Isa.upd,ite_eq_right (Ne.symm left)]
    exact base
  iterate 2 refine .store (by mod_bounds) ?_
  iterate 3 refine .assign (by mod_bounds) ?_
  refine .either ⟨trivial,⟨⟨trivial,by change 5005 < LinuxSeed.guestWords; decide⟩,trivial,?_⟩⟩
    .bounds (.branch ⟨trivial,trivial⟩ (fun _ => .bounds) ?_)
  · change m 5005 + 262144 < 2^64
    omega
  · intro fits
    mod_test fits
    have cost : s.regs R.out + (s.regs R.split-s.regs R.target) + 6*s.regs R.uses +
        (r.stop-s.regs R.proof) + 2 ≤ 2097152 := by omega
    exact .assign trivial (.label (copy_goal (ok.goal (Nat.le_refl _) own lt (Nat.le_trans hi r.cap)) lt hi
      proof cost tail))

end FormLang.Stage2.ModuleGuest.Safety
