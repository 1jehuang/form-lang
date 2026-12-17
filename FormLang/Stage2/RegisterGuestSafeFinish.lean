import FormLang.Stage2.RegisterGuestSafeFinishRows

/-! Safety from `finish` through the inclusive row index and the real
decimal power table. The last stored value is 10^19. It is never doubled,
and the power loop writes precisely the 20 entries used by `highest`. -/
namespace FormLang.Stage2.RegisterGuest.Safety

variable {heap : Nat} {s t : St}

private theorem FinishStart.keep (h : FinishStart heap s) (pc : t.regs R.pc = s.regs R.pc)
    (cursor : t.regs R.cursor = s.regs R.cursor) (mem : t.mem = s.mem) : FinishStart heap t := by
  refine ⟨h.heap_hi,mem.symm ▸ h.labels,?_,?_,?_,?_,?_,?_⟩
  · rw [pc,mem]; exact h.code
  · rw [pc]; exact h.pc_lo
  · rw [pc]; exact h.pc_hi
  · rw [pc]; exact h.pc_align
  · rw [cursor]; exact h.cursor
  · rw [cursor]; exact h.space

private theorem FinishStart.put (h : FinishStart heap s) {a v : Nat} (low : a < 2000000)
    (away : a < 10000 ∨ s.regs R.pc ≤ a) : FinishStart heap (store s a v) :=
  ⟨h.heap_hi,h.labels.put low,h.code.put away h.pc_align,h.pc_lo,h.pc_hi,h.pc_align,h.cursor,h.space⟩

namespace Finish

private def scaled (s : St) :=
  let x := s.regs R.val
  let twice := x+x
  let quad := twice+twice
  let t := store s (s.regs R.link) x
  let t := setReg (setReg t R.twice twice) R.quad quad
  setReg (setReg t R.val (quad+quad+twice)) R.link (s.regs R.link+1)

private theorem power (fuel : Nat) {k : Nat} (h : FinishStart heap s)
    (count : k + fuel = 19) (link : s.regs R.link = 5100+k) (val : s.regs R.val = 10^k)
    (init : ∀ i < k, s.mem (5100+i) = 10^i) : Guard B.power s := by
  induction fuel generalizing k s
  all_goals
    let t := store s (s.regs R.link) (s.regs R.val)
    have post : FinishStart heap t := h.put (by omega) (.inl (by omega))
    have grew (i : Nat) (hi : i < k+1) : t.mem (5100+i) = 10^i := by
      rw [show t.mem = Isa.upd s.mem (s.regs R.link) (s.regs R.val) from rfl, Isa.upd,link,val]
      split
      · rw [show k = i by omega]
      · exact init i (by omega)
    refine .store (by reg_bounds) ?_
  case zero =>
    have done : s.regs R.link = 5119 := by omega
    exact .yes (l := .header) ⟨trivial,trivial⟩ (decide_eq_true done)
      (header post (fun i hi => grew i (by omega)))
  case succ fuel ih =>
    have more : s.regs R.link ≠ 5119 := by omega
    have small : s.regs R.val ≤ 10^18 := by
      rw [val]; exact Nat.pow_le_pow_right (by decide) (by omega)
    refine .no (l := .header) ⟨trivial,trivial⟩ (decide_eq_false more) ?_
    iterate 4 refine .assign (by reg_bounds) ?_
    refine .jump (l := .power) ?_
    refine ih (s := scaled s) (k := k+1) (post.keep rfl rfl rfl) (by omega) ?_ ?_ grew
    · change s.regs R.link + 1 = _; omega
    · let x := s.regs R.val
      let y := x+x
      let z := y+y
      change z+z+y = _
      rw [Nat.pow_succ,← val]; unfold z y x; omega

private theorem powers (h : FinishStart heap s) : Guard B.powers s := by
  exact .assign trivial (.assign trivial (.label
    (power 19 (k := 0) (h.keep rfl rfl rfl) rfl rfl rfl (by intro i hi; omega))))

private theorem index {s : St} (h : FinishStart heap s) (le : s.regs R.p ≤ s.regs R.pc)
    (align : s.regs R.p % 4 = 0) (count : s.regs R.count ≤ s.regs R.p) : Guard B.index s := by
  have := h.pc_hi
  have := h.pc_align
  let t := store s (s.regs R.p + 100000) (s.regs R.count)
  have post : FinishStart heap t := h.put (by omega) (.inr (by omega))
  refine .store (by reg_bounds) (.branch (l := .powers) ⟨trivial,trivial⟩ (fun _ => powers post) ?_)
  intro miss
  have ne : s.regs R.p ≠ s.regs R.pc := of_decide_eq_false miss
  refine .assign (by reg_bounds) (.assign (by reg_bounds)
    (.jump (l := .index) (index (post.keep rfl rfl rfl) ?_ ?_ ?_)))
  · change s.regs R.p + 4 ≤ s.regs R.pc; omega
  · change (s.regs R.p + 4) % 4 = 0; omega
  · change s.regs R.count + 1 ≤ s.regs R.p + 4; omega
termination_by s.regs R.pc - s.regs R.p
decreasing_by
  change s.regs R.pc - (s.regs R.p + 4) < _
  omega

end Finish

theorem finish : FinishCut := by
  intro heap s h
  exact .skip ⟨trivial,trivial⟩ (.assign trivial (.assign trivial (.label
    (Finish.index (h.keep rfl rfl rfl) h.pc_lo (show 10000 % 4 = 0 by decide) (Nat.zero_le _)))))

end FormLang.Stage2.RegisterGuest.Safety
