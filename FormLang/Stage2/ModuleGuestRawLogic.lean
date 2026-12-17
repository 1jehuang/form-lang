import FormLang.Stage2.ModuleGuestBlocked
import FormLang.Stage2.ModuleGuestContract

/-! The unparsed argument slice reached by a recognized logic marker.
The scanner reaches the job header before attempting to resolve uses.
Consequently a malformed argument need not be the first guard to stop. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost

structure RawLogic (goal args : Cells) (s : St) : Prop where
  goalAt : At s.mem (s.regs R.target) goal
  nonempty : goal ≠ []
  lo : 8500000 ≤ s.regs R.target
  split : s.regs R.split = s.regs R.target + goal.length
  hi : s.regs R.split ≤ s.regs R.proof
  data : At s.mem (s.regs R.proof) args
  stop : s.regs R.proof + args.length = s.regs R.stop

/-- All the guards checked during expansion after the job name and NUL.
The implicit final NUL is counted only in the aggregate limit. -/
def Expandable (prior : List Decl) (goal args : Cells) (out : Nat) : Prop :=
  ∃ deps script gs, readUses (args.splitOn 59) = some (deps,script) ∧
    Dependencies prior deps gs ∧ fits ⟨goal,deps,script⟩ gs ∧
    (Logic.payload ⟨goal,deps,script⟩ gs).length ≤ 262144 ∧
    out + (Logic.payload ⟨goal,deps,script⟩ gs).length + 1 ≤ 2097152

structure MalformedLogic (s t : St) : Prop where
  run : Run B.statement_space s B.job t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.p → i ≠ R.ch → i ≠ R.key → i ≠ R.kind → i ≠ R.start →
    i ≠ R.target → i ≠ R.split → i ≠ R.proof → t.regs i = s.regs i
  kind : t.regs R.kind = 4
  raw : ∃ goal args, RawLogic goal args t ∧ readUses (args.splitOn 59) = none

theorem LogicSlice.raw {p : Logic} {s : St} (h : LogicSlice p s) :
    ∃ args, RawLogic p.goal args s ∧ readUses (args.splitOn 59) = some (p.uses,p.tactics) := by
  obtain ⟨args,data,stop,used⟩ := h.script
  exact ⟨args,⟨h.goal,h.nonempty,h.lo,h.split,h.hi,data,stop⟩,uses_iff.mpr used⟩

end FormLang.Stage2.ModuleGuest
