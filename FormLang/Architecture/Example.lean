import FormLang.Sys.Core

namespace FormLang.Architecture.Example
open Isa Sys

def read (s : Isa.MSt) : Nat := s.regs 0

private def addConst (n : Nat) : Sys Unit := do
  let k ← imm n
  setAdd (arg 0) (arg 0) k

def inc : Sys Unit := addConst 1

theorem inc_spec (s : MSt) :
    ∃ t c, Eval (gen inc) s t c ∧ read t = read s + 1 ∧ c.get .instr = 2 :=
  ⟨_, _, straight_eval (gen inc) rfl s, rfl, rfl⟩

def mutant : Sys Unit := addConst 2

theorem mutant_fails (s : MSt) :
    ¬ ∃ t c, Eval (gen mutant) s t c ∧ read t = read s + 1 ∧ c.get .instr = 2 := by
  rintro ⟨t, c, h, heq, _⟩
  rw [(h.det (straight_eval (gen mutant) rfl s)).1] at heq
  change read s + 2 = read s + 1 at heq
  omega

end FormLang.Architecture.Example
