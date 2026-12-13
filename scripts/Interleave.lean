import Lean
import FormLang.Architecture.Interleave

namespace FormLang.Architecture.Concurrent.Interleave.Regression
open Isa Sys Counterexample

/-- Argument zero points to the shared word. Argument one is the increment.
Allocate distinct temporaries, so this is not a scratch-register collision. -/
def increment : Sys Unit := do
  let x ← load (arg 0)
  setAdd x x (arg 1)
  store (arg 0) x

def lhs := compile (gen increment 16)
def rhs := compile (gen increment 17)
def start : State := ⟨0, 0, ⟨fun r => r, fun _ => 0⟩⟩
def bad (s : MSt) := decide (s.mem 0 ≠ 2)
def race (n : Nat) := search (edges lhs rhs) (violation lhs rhs bad) n start

theorem schedule : (race 6).map (List.map Prod.fst) =
    some [false,false,true,false,true,true] := by rfl

theorem shallow : race 5 = none := by rfl

theorem lost : ∃ t a b, Finish lhs rhs start t a b ∧ bad t = true ∧
    a.get .instr + b.get .instr ≤ 6 := by
  apply (search_iff _).mp
  intro h
  have := schedule
  change race 6 = none at h
  rw [h] at this
  contradiction

/-- No serial execution in either order loses an increment. -/
theorem serial (i j : Nat) (u t : MSt) (a b : Cost Res)
    (l : Steps (compile (gen increment (16+i))) 0 start.machine 3 u a)
    (r : Steps (compile (gen increment (16+j))) 0 u 3 t b) : bad t = false := by
  have run (n : Nat) (s : MSt) := compile_run (straight_eval (gen increment (16+n)) rfl s)
  obtain ⟨rfl,_⟩ := Steps.det (fetch_end _) (run i start.machine) l
  obtain ⟨rfl,_⟩ := Steps.det (fetch_end _) (run j _) r
  let body (k : Nat) := Stmt.seq (.seq (.basic (.ld k 0)) (.basic (.add k k 1))) (.basic (.st 0 k))
  change decide ((srun (body (16+j)) (srun (body (16+i)) start.machine)).mem 0 ≠ 2) = false
  simp [body, start, srun, execB, upd, show 0 ≠ 16+i by omega,
    show 1 ≠ 16+i by omega, show 0 ≠ 16+j by omega]

theorem incompatible : ¬ Movers lhs rhs := by
  intro h
  obtain ⟨t,a,b,run,hb,_⟩ := lost
  obtain ⟨u,l,r⟩ := serialize h run
  exact Bool.false_ne_true ((serial 0 1 u t a b l r).symm.trans hb)

open Lean in
run_meta do
  for n in #[``serialize, ``observe, ``search_iff, ``schedule, ``shallow, ``incompatible] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M5 interleaving: {n} checked"

end FormLang.Architecture.Concurrent.Interleave.Regression
