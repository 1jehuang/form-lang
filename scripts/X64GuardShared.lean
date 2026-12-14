import Lean
import FormLang.Backend.X64GuardShared

/-! Regressions for confinement under foreign writes to shared cells. -/
namespace FormLang.Backend.X64.TsoCfg.Base.Shared.Regression
open Sys.Tso

def ptrHome (a : Nat) : Bool := a == 7

/-- Store through the pinned home, then load back through it. -/
def good : List XInstr := [.st 7 0, .ld 0 7]

/-- Mutant: overwrite the pinned home before storing through it. -/
def bad : List XInstr := [.movI 7 4160, .st 7 0]

example : pinned ptrHome good = true := by decide
example : pinned ptrHome bad = false := by decide

def start : Machine := ⟨[⟨good,0,fun r => if r = 7 then 4152 else 9,[],false⟩],fun _ => 0⟩

private theorem issue : Step start ⟨[⟨good,1,fun r => if r = 7 then 4152 else 9,[(4152,9)],false⟩],fun _ => 0⟩ := by
  refine ⟨0,by decide,_,_,.issue (.data (i := .st 7 0) rfl .store),?_⟩
  rfl

/-- A peer overwrites the shared cell 4152 while our store to it is still
buffered, then our flush lands. The foreign value is not projected away:
it is the same cell that the native code owns. -/
theorem shared_cell :
    Prefix.Trace Shared start
      [start,⟨[⟨good,1,fun r => if r = 7 then 4152 else 9,[(4152,9)],false⟩],fun _ => 0⟩,
        ⟨[⟨good,1,fun r => if r = 7 then 4152 else 9,[(4152,9)],false⟩],Isa.upd (fun _ => 0) 4152 77⟩,
        ⟨[⟨good,1,fun r => if r = 7 then 4152 else 9,[],false⟩],
          Isa.upd (Isa.upd (fun _ => 0) 4152 77) 4152 9⟩] := by
  refine .next (Or.inl issue) ?_
  refine Prefix.Trace.next (R := Shared)
    (y := ⟨[⟨good,1,fun r => if r = 7 then 4152 else 9,[(4152,9)],false⟩],Isa.upd (fun _ => 0) 4152 77⟩)
    (Or.inr rfl) ?_
  refine Prefix.Trace.next (R := Shared) (Or.inl ?_) (.stop _)
  exact ⟨0,by decide,_,_,.flush,rfl⟩

example :=
  confined (A := fun a => ptrHome a = true) (fun u hu => by
      simp [start] at hu; subst hu
      exact (pinned_iff ptrHome good).mp (by decide))
    (fun u hu w hw => by simp [start] at hu; subst hu; cases hw)
    shared_cell

/-- Without pinning the guarantee is false: the mutant queues address 4160,
which no initial pointer register names. -/
example : ∃ y, Step ⟨[⟨bad,1,fun r => if r = 7 then 4160 else 9,[],false⟩],fun _ => 0⟩ y ∧
    ∃ u ∈ y.cpus, (4160,9) ∈ u.buf := by
  refine ⟨_,⟨0,by decide,_,_,.issue (.data (i := .st 7 0) rfl .store),rfl⟩,_,.head _,?_⟩
  simp [W64]

open Lean in
run_meta do
  for n in #[``confined, ``launch_confined, ``native_frame, ``pinned_iff, ``shared_cell] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.Base.Shared.Regression
