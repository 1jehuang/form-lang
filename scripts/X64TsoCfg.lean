import Lean
import FormLang.Backend.X64TsoCfg

namespace FormLang.Backend.X64.TsoCfg.Regression
open Isa Sys.Tso

private def zero : Nat → Nat := fun _ => 0
private def one := upd zero 0 1
private def program : List Control.Instr :=
  [.branchZero 0 2, .jump 99, .effect (.basic (.li 0 1)), .jump 0]
private def source : Control.Machine := ⟨[⟨program,0,zero,[(0,1)]⟩],zero⟩

-- Displacements are relative to the retiring instruction, including JZ.
example : lower program = [.test 0, .jz 2, .jmp 3, .movI 0 1, .jmp (-4)] := rfl

private theorem initial : Control.Inv source := by
  refine ⟨fun _ => Nat.zero_le _,?_⟩
  intro u hu
  simp [source] at hu
  subst u
  refine ⟨?_,fun _ => Nat.zero_le _,?_⟩
  · intro o ho
    simp [program] at ho
    subst o
    exact Nat.le_refl _
  · intro w hw
    simp at hw
    subst w
    exact Nat.le_refl _

private def state (pc : Int) (r : Nat → Nat) (z : Bool) : Machine :=
  ⟨[⟨lower program,pc,r,[],z⟩],one⟩
private def pending : Machine := ⟨[⟨lower program,1,zero,[(0,1)],true⟩],zero⟩
private def samples := [compileMachine source, pending, state 1 zero true,
  state 3 zero true, state 4 one true, state 0 one true, state 1 one false,
  state 2 one false, state 5 one false]

private theorem single {u v m n} (act : Local u m v n) :
    Step ⟨[u],m⟩ ⟨[v],n⟩ := ⟨0,by simp,v,n,act,rfl⟩

/-- Flush between TEST and JZ, take the branch, change the tested register,
loop back, fall through on the second visit and jump outside the image. -/
theorem execution : Prefix.Trace Step (compileMachine source) samples := by
  apply Prefix.Trace.next (single (.issue (.test (r := 0) rfl)))
  apply Prefix.Trace.next (single .flush)
  apply Prefix.Trace.next (single (.issue (.branch (o := 2) rfl rfl)))
  apply Prefix.Trace.next (single (.issue (.data (i := .movI 0 1) rfl .imm)))
  apply Prefix.Trace.next (single (.issue (.jump (o := -4) rfl rfl)))
  apply Prefix.Trace.next (single (.issue (.test (r := 0) rfl)))
  apply Prefix.Trace.next (single (.issue (.branch (o := 2) rfl rfl)))
  apply Prefix.Trace.next (single (.issue (.jump (o := 3) rfl rfl)))
  exact .stop _

theorem replay : ∃ cs, Prefix.Trace SampleStep source cs ∧ Prefix.Aligned Related cs samples :=
  compile_trace execution initial

open Lean in
run_meta do
  for n in #[``compile_trace, ``replay] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.Regression
