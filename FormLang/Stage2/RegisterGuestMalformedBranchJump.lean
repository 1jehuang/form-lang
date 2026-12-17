import FormLang.Stage2.RegisterGuestBranchRows

/-!
# Malformed jump targets in the running register assembler

The `jump` block is shared by a standalone `goto` and the suffix of an
`if`. A missing or ungapped name stops before the row. A valid name with
trailing junk writes the entire row and stops at `next_line`.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Marked MarkedRow)
open NamedParse (Names Token gotoKey)

variable {d : Dict} {ns vs : Names} {us : MarkedRow} {g : Bool} {s : St}
  {m : Nat → Nat} {p : Nat}

private theorem jump_name (tape : Tape d m p (us ++ [lf])) (high : 2000000 ≤ m p)
    (space : m (p+1) ≠ 0) : ∃ x rest, us = (.name x,true) :: rest := by
  cases us with
  | nil => exact False.elim (space tape.1.gap)
  | cons t ts =>
    obtain ⟨tok,gap⟩ := t
    have separated : gap = true := by
      rw [← Bool.not_eq_false]
      exact fun e => space (by rw [tape.1.gap,e]; rfl)
    subst gap
    rw [tape.1.code] at high
    cases tok with
    | name x => exact ⟨x,ts,rfl⟩
    | lit => change 2000000 ≤ 1 at high; omega
    | eol => change 2000000 ≤ 10 at high; omega
    | sym b =>
      have ok : b ≤ 127 := tape.1.ok.2
      change 2000000 ≤ b at high
      omega

private theorem not_line {tok : Marked} (sym : Symbols d ns vs m) (cell : Cell d m p tok)
    (clean : tok.1 ≠ Token.eol) : m p ≠ 10 := by
  rw [cell.code]
  have ok := cell.ok
  cases h : tok.1 <;> rw [h] at ok <;> simp only [tag,known] at ok ⊢
  · have := (sym.bounds _ ok).1
    omega
  · decide
  · omega
  · exact False.elim (clean h)

/-- `bound` includes room for all comparison stores that can precede
`jump`. There is no intervening capacity test before the final LF. -/
theorem jump_tail_malformed (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) (((.name gotoKey,g) :: us) ++ [lf]))
    (clean : ∀ tok ∈ us, tok.1 ≠ Token.eol) (lo : 1500000 ≤ s.regs R.p)
    (bound : s.regs R.pc < 75696) (bad : ¬ ∃ x, us = [(.name x,true)]) :
    ∃ t, Run B.jump s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 := by
  let q := setReg (setReg s R.p (s.regs R.p + 3)) R.name (s.mem (s.regs R.p + 3))
  by_cases low : s.mem (s.regs R.p + 3) < 2000000
  · exact ⟨q,Run.assign (Run.assign (Run.yes (l := .halt) (decide_eq_true low) Run.refl)),rfl,rfl⟩
  by_cases tight : s.mem (s.regs R.p + 3 + 1) = 0
  · exact ⟨q,Run.assign (Run.assign (Run.no (decide_eq_false low)
      (Run.yes (l := .halt) (decide_eq_true tight) Run.refl))),rfl,rfl⟩
  obtain ⟨x,rest,rfl⟩ := jump_name (us := us) tape.2 (Nat.le_of_not_lt low) tight
  cases rest with
  | nil => exact False.elim (bad ⟨x,rfl⟩)
  | cons tok ts =>
    have junk := not_line sym tape.2.2.1 (clean tok (.tail _ (.head _)))
    obtain ⟨t,run,out⟩ := Branch.jump_run (s := s) g tape.2.1 (sym.bounds _ tape.2.1.name.2).1
    have endPos : t.regs R.p = s.regs R.p + 6 := out.p
    have endPC : t.regs R.pc = s.regs R.pc + 4 := out.pc
    have keep (i : Nat) (hi : 524285 ≤ i) : t.mem i = s.mem i :=
      Branch.unchanged out i (.inr (by omega)) (.inr (by omega))
    have miss : t.mem (t.regs R.p) ≠ 10 := by
      rw [endPos,keep _ (by omega)]
      exact junk
    exact ⟨_,run.trans (Run.yes (l := .halt) (decide_eq_true miss) Run.refl),
      keep _ (by decide),keep _ (by decide)⟩

end FormLang.Stage2.RegisterGuest
