import FormLang.Stage2.RegisterGuestExprResult

/-! The failure branches for malformed and unresolved scalar atoms are
independent of capacity, mode, and any already-open load frames. -/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Marked)
open NamedParse (Names Token)

variable {s : St} {d : Dict} {ns vs : Names} {m : Nat → Nat} {p : Nat} {tok : Marked}

/-- The lexer has already bounded literals. A vector-only name does not
qualify as a scalar, even if its tag denotes a valid dictionary node. -/
def AtomStart (ns : Names) : Token → Prop
  | .name x => x ∈ ns
  | .lit _ => True
  | .sym c => c = 91
  | .eol => False

private theorem bad_atom_tag (sym : Symbols d ns vs m) (cell : Cell d m p tok)
    (bad : ¬AtomStart ns tok.1) : m p ≠ 91 ∧ m p ≠ 1 ∧
    (m p < 2000000 ∨ m (m p + 3) = 0 ∨ 33 ≤ m (m p + 3)) := by
  rw [cell.code]
  have knownTok := cell.ok
  cases eq : tok.1 <;> rw [eq] at bad knownTok <;> simp only [AtomStart,known,tag] at bad knownTok ⊢
  · rename_i x
    have low := (sym.bounds _ knownTok).1
    refine ⟨by omega,by omega,.inr ?_⟩
    by_cases live : m (d x + 3) = 0
    · exact .inl live
    right
    apply Nat.le_of_not_lt
    intro small
    obtain ⟨i,hit,_⟩ := (sym.lookup_scalar knownTok).mp ⟨live,small⟩
    rw [(NamedParse.resolve_none ns x).mpr bad] at hit
    contradiction
  · exact False.elim (bad trivial)
  · exact ⟨bad,by omega,.inl (by omega)⟩
  · exact ⟨by decide,by decide,.inl (by decide)⟩

/-- Applies at a pending RHS or under any number of `[` as well as at the
beginning of the expression. Each branch fails before writing memory. -/
theorem atom_bad_start (sym : Symbols d ns vs s.mem) (cell : Cell d s.mem (s.regs R.p) tok)
    (bad : ¬AtomStart ns tok.1) : ∃ t, Run B.atom s B.halt t ∧ t.mem = s.mem := by
  by_cases over : 75536 ≤ s.regs R.pc
  · exact ⟨_,Run.yes (l := .halt) (decide_eq_true over) Run.refl,rfl⟩
  obtain ⟨noOpen,noLit,missing⟩ := bad_atom_tag sym cell bad
  refine ⟨ExprExec.read s,Run.no (decide_eq_false over) ?_,rfl⟩
  refine Run.assign (Run.assign (Run.no (decide_eq_false noOpen) ?_))
  refine Run.no (decide_eq_false noLit) ?_
  by_cases low : s.mem (s.regs R.p) < 2000000
  · exact Run.yes (l := .halt) (decide_eq_true low) Run.refl
  refine Run.no (decide_eq_false low) ?_
  by_cases zero : s.mem (s.mem (s.regs R.p) + 3) = 0
  · exact Run.yes (l := .halt) (decide_eq_true zero) Run.refl
  exact Run.no (decide_eq_false zero) (Run.yes (l := .halt)
    (decide_eq_true ((missing.resolve_left low).resolve_left zero)) Run.refl)

theorem expr_bad_start (sym : Symbols d ns vs s.mem) (cell : Cell d s.mem (s.regs R.p) tok)
    (bad : ¬AtomStart ns tok.1) : ∃ t, Run B.expression s B.halt t ∧ t.mem = s.mem := by
  obtain ⟨t,run,same⟩ := atom_bad_start (s := ExprExec.entryState s) sym cell bad
  exact ⟨_,(ExprExec.entry_run _).trans run,same⟩

end FormLang.Stage2.RegisterGuest
