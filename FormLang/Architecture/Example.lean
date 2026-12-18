import FormLang.Sys.Exec

namespace FormLang.Architecture.Example
open Isa Sys

def read (s : Isa.MSt) : Nat := s.regs 0

private def addConst (n : Nat) : Stmt := .seq (.basic (.li 16 n)) (.basic (.add 0 0 16))

def inc : Stmt := addConst 1

theorem inc_spec (s : MSt) :
    ∃ t c, Eval inc s t c ∧ read t = read s + 1 ∧ c.get .instr = 2 :=
  ⟨_, _, straight_eval inc rfl s, rfl, rfl⟩

def mutant : Stmt := addConst 2

theorem mutant_fails (s : MSt) :
    ¬ ∃ t c, Eval mutant s t c ∧ read t = read s + 1 ∧ c.get .instr = 2 := by
  rintro ⟨t, c, h, heq, _⟩
  rw [(h.det (straight_eval mutant rfl s)).1] at heq
  change read s + 2 = read s + 1 at heq
  omega

end FormLang.Architecture.Example
