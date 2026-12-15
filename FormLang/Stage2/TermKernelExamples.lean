import FormLang.Stage2.TermKernel

/-! Positive and negative controls for the exact word checker, separate from
its proofs on arbitrary frames. All expected tables are explicit. -/
namespace FormLang.Stage2.TermKernel.Regression

/-- `KernelClient.form`: reduce `(fun (X : Type) => X) Prop` to `Prop`,
then use global 1 twice to prove `forall P : Prop, P → P`. -/
def client : List Nat :=
  [23, 0,1, 0,1, 3,0, 1,1, 5,0, 0,0, 6,0, 7,0,
       2,1, 3,0, 1,1, 3,0, 1,2, 4,0, 4,0,
       2,1, 3,0, 1,1, 3,0, 1,1, 5,0, 5,0, 8,0]

def propRow : Decl := ⟨.defn, 2, .sort 1, .sort 0⟩

def idTarget : Term := .pi (.sort 0) (.pi (.var 1) (.var 2))
def idWitness : Term := .lam (.sort 0) (.lam (.var 1) (.var 1))
def idRow : Decl := ⟨.thm, 0, idTarget, idWitness⟩

theorem client_table : verify client = .ok [propRow, idRow] := by rfl

theorem client_count : check client 2 = true ∧ check client 1 = false := by
  simp [check, client_table]

theorem client_checked : Typing [] idTarget (.sort 0) ∧ Typing [] idWitness idTarget :=
  ((verify_sound client_table).2.1.mem (d := idRow) (by simp)).theorem_typing rfl

/-- Theorem rows are themselves transparent. Apply the imported identity
to a proposition at index 2 and then to its proof at index 1. Both the
dependent result type and the returned function body require rewriting. -/
def useTheorem : List Nat :=
  42 :: (client.tail ++
    [2,1, 3,0, 1,1, 3,0, 1,2, 4,0, 4,0,
     2,1, 3,0, 1,1, 3,0, 2,2, 1,2, 6,0, 1,1, 6,0, 5,0, 5,0, 8,0])

theorem transparent_theorem : verify useTheorem = .ok [propRow, idRow, idRow] := by rfl

/-- Substituting the argument lambda for `F` below another binder exposes
an inner redex: `(fun F P => F P) (fun Q => Q)` normalizes to `fun P => P`. -/
def hereditary : List Nat :=
  [22, 0,0, 3,0, 0,0, 4,0,
       0,0, 3,0, 0,0, 4,0, 3,0, 0,0, 3,0, 1,2, 1,1, 6,0, 5,0, 5,0,
       0,0, 3,0, 1,1, 5,0, 6,0, 7,0]

theorem nested_beta : verifyWith .small hereditary =
    .ok [⟨.defn, 1, .pi (.sort 0) (.sort 0), .lam (.sort 0) (.var 1)⟩] := by rfl

/-- At cutoff 1, bound variable 1 stays fixed, 2 is replaced by the
lifted argument and 3 drops by one. This checks the open-argument case. -/
theorem capture_avoiding :
    Term.rewrite 5 (.var 2) 0 (.lam (.sort 0) (.app (.var 1) (.app (.var 2) (.var 3)))) =
      some (.lam (.sort 0) (.app (.var 1) (.app (.var 3) (.var 2)))) ∧
    Term.rewrite 0 (.var 2) 0 (.var 1) = none := by decide

theorem levels : piLevel 4 0 = 0 ∧ piLevel 4 2 = 4 ∧ piLevel 4 6 = 6 := by decide

/-- Same operand stack, different declaration kind. No cumulativity. -/
theorem commit_contrast :
    verify [3, 0,1, 0,0, 7,0] = .ok [propRow] ∧
    verify [3, 0,1, 0,0, 8,0] = .error 1 ∧
    verify [3, 0,2, 0,0, 7,0] = .error 1 := ⟨rfl,rfl,rfl⟩

/-- Check rejection *before* the finish guard. The first application would
be well typed using the frozen lambda, but has only one operand in scope. -/
theorem bad_stacks :
    run 10 initial [0,0, 3,0, 1,1, 5,0, 0,0, 3,0, 1,1, 6,0] = .error 1 ∧
    run 10 initial [0,0, 3,0, 0,0, 0,0, 4,0] = .error 1 ∧
    run 10 initial [0,0, 3,0, 0,1, 0,0, 7,0] = .error 1 ∧
    run 10 initial [0,0, 0,1, 0,0, 7,0] = .error 1 ∧
    run 10 initial [0,0, 3,0, 1,2] = .error 1 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem bad_pairs :
    run 10 initial [0,32] = .error 1 ∧ run 10 initial [1,0] = .error 1 ∧
    run 10 initial [2,0] = .error 1 ∧ run 10 initial [0,0, 3,1] = .error 1 ∧
    run 10 initial [9,0] = .error 1 ∧ run 10 initial [0] = .error 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Truncation, trailing pairs, zero declarations, next-global lookup,
and a successful prefix with an unfinished operand. -/
theorem bad_frames :
    verdict .hosted [3, 0,1, 0,0] = (1,0) ∧
    verdict .hosted [2, 0,1, 0,0, 7,0] = (1,0) ∧ verdict .hosted [0] = (1,0) ∧
    verdict .hosted [4, 0,1, 0,0, 7,0, 2,2] = (2,0) ∧
    verdict .hosted [4, 0,1, 0,0, 7,0, 2,1] = (2,0) := ⟨rfl,rfl,rfl,rfl,rfl⟩

end FormLang.Stage2.TermKernel.Regression
