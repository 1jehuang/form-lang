import FormLang.Stage2.RegisterGuestSafetyCuts

/-! The digit loop needs no promise of a valid decimal. Its width and
last-digit branches guard the multiplication by ten and the final add.
A NUL at the upper source bound also limits the lookahead read. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Lexing

variable {s : St} {stop : Nat}

private theorem accumulate (hi : s.regs R.p < 655360)
    (fit : 10 * s.regs R.val + (s.regs R.ch - 48) < 2^64)
    (tail : ∀ {t : St}, t.mem = s.mem → t.regs R.heap = s.regs R.heap →
      t.regs R.cursor = s.regs R.cursor → t.regs R.count = s.regs R.count →
      t.regs R.p = s.regs R.p + 1 → t.regs R.ch = s.mem (s.regs R.p + 1) →
      Guard (B.accumulate.drop 6) t) : Guard B.accumulate s := by
  refine .assign (by reg_bounds) (.assign (by reg_bounds) (.assign ⟨trivial,trivial⟩ ?_))
  refine .assign (by reg_bounds) (.assign (by reg_bounds) (.assign (by reg_bounds) ?_))
  exact tail rfl rfl rfl rfl rfl rfl

private theorem digit (end_hi : stop ≤ 655360) (zero : s.mem stop = 0)
    (pos : s.regs R.p < stop) (ch : s.regs R.ch ≤ 57)
    (tail : ∀ {t : St}, t.mem = s.mem → t.regs R.heap = s.regs R.heap →
      t.regs R.cursor = s.regs R.cursor → s.regs R.p < t.regs R.p →
      t.regs R.p ≤ stop → t.regs R.p ≤ s.regs R.count → Guard B.literal t) :
    Guard B.digit s := by
  induction fuel : stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .check ⟨trivial,trivial⟩ ?_
    intro fits
    have width : s.regs R.p < s.regs R.count := Nat.lt_of_not_ge (of_decide_eq_false fits)
    have go (fit : 10 * s.regs R.val + (s.regs R.ch - 48) < 2^64) : Guard B.accumulate s := by
      apply accumulate (by omega) fit
      intro t mem heap cursor count p next
      have done : Guard B.literal t := tail mem heap cursor (by omega) (by omega) (by omega)
      refine .branch ⟨trivial,trivial⟩ (fun _ => done) ?_
      intro lo
      refine .branch ⟨trivial,trivial⟩ ?_ (fun _ => .label done)
      intro hi
      have lower : 48 ≤ t.regs R.ch := Nat.le_of_not_lt (of_decide_eq_false lo)
      have upper : t.regs R.ch ≤ 57 := of_decide_eq_true hi
      have more : t.regs R.p < stop := by
        by_cases eq : s.regs R.p + 1 = stop
        · rw [eq,zero] at next; omega
        · omega
      refine ih (stop - t.regs R.p) (by omega) (mem ▸ zero) more upper ?_ rfl
      intro u ram h k progress bound size
      exact tail (ram.trans mem) (h.trans heap) (k.trans cursor) (by omega) bound (by omega)
    refine .branch ⟨trivial,trivial⟩ ?_ ?_
    · intro low
      have less : s.regs R.val < 1844674407370955161 := of_decide_eq_true low
      exact go (by omega)
    · intro _
      refine .check ⟨trivial,trivial⟩ (fun high => .check ⟨trivial,trivial⟩ (fun last => .label ?_))
      have max : s.regs R.val ≤ 1844674407370955161 := Nat.le_of_not_lt (of_decide_eq_false high)
      have digit : s.regs R.ch ≤ 53 := Nat.le_of_not_lt (of_decide_eq_false last)
      exact go (by omega)

theorem numeral (end_hi : stop ≤ 655360) (zero : s.mem stop = 0)
    (pos : s.regs R.p < stop) (ch : s.regs R.ch ≤ 57)
    (tail : ∀ {t : St}, t.mem = s.mem → t.regs R.heap = s.regs R.heap →
      t.regs R.cursor = s.regs R.cursor → s.regs R.p < t.regs R.p →
      t.regs R.p ≤ stop → t.regs R.p ≤ s.regs R.p + 20 → Guard B.literal t) :
    Guard B.numeral s := by
  exact .assign (by reg_bounds) (.assign trivial (.label (digit end_hi zero pos ch tail)))

end FormLang.Stage2.RegisterGuest.Safety.Lexing
