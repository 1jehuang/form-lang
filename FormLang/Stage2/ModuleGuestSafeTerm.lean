import FormLang.Stage2.ModuleGuestSafeJob

/-! The LF separators for both joined buffers can be charged to a row
delimiter, including for the last unterminated row. The two copy loops
require nonempty source spans, established by the identifier check. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {r : Row} {s : St} {endAt : Nat}

private theorem copy_term (ok : OK r r.stop s) (pos : s.regs R.p < r.stop)
    (room : s.regs R.terms + (r.stop-s.regs R.p) ≤ 2900000 + (r.stop+1-r.base))
    (tail : Next r) : Guard B.copy_term s := by
  induction fuel : r.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := r.cap
    have := ok.stop
    have := ok.room.2.1
    have paid : s.regs R.terms+1 ≤ 2900000 + (r.stop+1-r.base) := by omega
    have go : Guard B.copy_char s := by
      refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds)
        (.branch ⟨trivial,trivial⟩ ?_ (fun _ => .jump (tail (ok.addTerm paid))))))
      intro more
      have cont : s.regs R.p+1 < s.regs R.stop := of_decide_eq_true more
      rw [ok.stop] at cont
      have cost : s.regs R.terms+1 + (r.stop-(s.regs R.p+1)) ≤ 2900000 + (r.stop+1-r.base) := by
        omega
      exact ih (r.stop-(s.regs R.p+1)) (by omega) (ok.addTerm paid) cont cost rfl
    exact .either ⟨trivial,trivial⟩ go (.either (by mod_bounds) .bad_import (.label go))

private theorem copy_name (ok : OK r r.stop s) (last : s.mem 5004 = endAt)
    (pos : s.regs R.p < endAt) (hi : endAt ≤ r.stop) (line : r.line < r.stop)
    (names : s.regs R.names + (endAt-s.regs R.p) ≤ 2100000 + (r.stop+1-r.base))
    (terms : s.regs R.terms + (r.stop-r.line) ≤ 2900000 + (r.stop+1-r.base))
    (tail : Next r) : Guard B.copy_name s := by
  induction fuel : endAt - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := r.cap
    have := ok.room.1
    have := ok.names.1
    have paid : s.regs R.names+1 ≤ 2100000 + (r.stop+1-r.base) := by omega
    refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds)
      (.branch (by mod_bounds) ?_ ?_)))
    · intro more
      have cont : s.regs R.p+1 < Isa.upd s.mem (s.regs R.names) (s.mem (s.regs R.p)) 5004 :=
        of_decide_eq_true more
      have same : Isa.upd s.mem (s.regs R.names) (s.mem (s.regs R.p)) 5004 = endAt :=
        (ite_eq_right (show 5004 ≠ s.regs R.names by omega)).trans last
      rw [same] at cont
      have cost : s.regs R.names+1 + (endAt-(s.regs R.p+1)) ≤ 2100000 + (r.stop+1-r.base) := by
        omega
      exact ih (endAt-(s.regs R.p+1)) (by omega) (ok.addName paid) same cont cost terms rfl
    · have live : s.regs R.line < r.stop := by rwa [ok.line]
      have cost : s.regs R.terms + (r.stop-s.regs R.line) ≤ 2900000 + (r.stop+1-r.base) := by
        rwa [ok.line]
      exact fun _ => .assign trivial (.label (copy_term (ok.addName paid) live cost tail))

private theorem term_name (ok : OK r r.stop s) (lo : r.line ≤ s.mem 5003)
    (lt : s.mem 5003 < s.mem 5004) (hi : s.mem 5004 ≤ r.stop)
    (names : s.regs R.names ≤ 2100000 + (r.line-r.base) + 1)
    (terms : s.regs R.terms ≤ 2900000 + (r.line-r.base) + 1) (tail : Next r) :
    Guard B.term_name s := by
  have := r.left
  have nameCost : s.regs R.names + (s.mem 5004 - s.mem 5003) ≤ 2100000 + (r.stop+1-r.base) := by
    omega
  have termCost : s.regs R.terms + (r.stop-r.line) ≤ 2900000 + (r.stop+1-r.base) := by omega
  exact .assign (by mod_bounds) (.label (copy_name ok rfl lt hi (by omega) nameCost termCost tail))

theorem terms (ok : OK r r.stop s) (head : Ready r s) (tail : Next r) : Guard B.term s := by
  have := head.names
  have := head.terms
  have := ok.names.1
  have := ok.terms.1
  have := ok.room
  have := r.left
  have := r.right
  refine .either ⟨trivial,trivial⟩ (term_name ok head.lo head.lt head.hi (by omega) (by omega) tail) ?_
  iterate 2 refine .store (by mod_bounds) (.assign (by mod_bounds) ?_)
  have saved (i : Nat) (small : i ≤ 5004) :
      Isa.upd (Isa.upd s.mem (s.regs R.names) 10) (s.regs R.terms) 10 i = s.mem i := by
    rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]
  have n := saved 5003 (by decide)
  have e := saved 5004 (by decide)
  refine .label (term_name ((ok.addName (by omega)).addTerm (by omega)) ?_ ?_ ?_
    (Nat.succ_le_succ head.names) (Nat.succ_le_succ head.terms) tail)
  · exact Nat.le_trans head.lo (Nat.le_of_eq n.symm)
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq n) (Nat.lt_of_lt_of_le head.lt (Nat.le_of_eq e.symm))
  · exact Nat.le_trans (Nat.le_of_eq e) head.hi

end FormLang.Stage2.ModuleGuest.Safety
