import FormLang.Stage2.HostPort

/-!
# Dynamic safety at source level

These local checks mention only evaluated load/store addresses and actual
additions. In particular no scratch bounds, compare flags or addresses of
untaken edges are needed. A checked path erases to the same `Path`.
-/
namespace FormLang.Stage2.HostPort
open NamedControl (Cmd Test)
open NamedScalar (State Expr)
open NamedParse (Bytes)

variable {n : Nat}

def SafeExpr {b} (e : Expr n b) (s : State n) : Prop :=
  match e with
  | .reg _ | .lit _ => True
  | .load a => SafeExpr a s ∧ a.eval s < 33554432
  | .bin a .add b => SafeExpr a s ∧ SafeExpr b s ∧ a.eval s + b.eval s < 2^64
  | .bin a .sub b => SafeExpr a s ∧ SafeExpr b s

def SafeHead (q : List (Cmd n)) (s : State n) : Prop :=
  match q with
  | .scalar (.assign _ e) :: _ => SafeExpr e s
  | .scalar (.store a e) :: _ => SafeExpr a s ∧ SafeExpr e s ∧ a.eval s < 33554432
  | .branch a _ :: _ => SafeExpr a.lhs s ∧ SafeExpr a.rhs s
  | _ => True

inductive SafePath (p : List (Cmd n)) :
    List (Cmd n) → State n → List (Cmd n) → State n → List Event → Prop where
  | refl {q s} : SafePath p q s q s []
  | step {q s r t u z es fs} : Step p q s r t es → SafeHead q s →
      SafePath p r t u z fs → SafePath p q s u z (es ++ fs)

namespace SafePath
variable {p q r u pre next : List (Cmd n)} {s t z : State n} {es fs : List Event}
  {i : Fin n} {addr e : Expr n true} {x : Bytes} {a : Test n}

theorem toPath (h : SafePath p q s r t es) : Path p q s r t es := by
  induction h with
  | refl => exact .refl
  | step one _ _ ih => exact .step one ih

theorem trans (head : SafePath p q s r t es) (tail : SafePath p r t u z fs) :
    SafePath p q s u z (es ++ fs) := by
  induction head with
  | refl => exact tail
  | step one safe _ ih => rw [List.append_assoc]; exact step one safe (ih tail)

theorem thenSilent (head : SafePath p q s r t es) (tail : SafePath p r t u z []) :
    SafePath p q s u z es := by simpa using head.trans tail

theorem assign (eok : SafeExpr e s) (tail : SafePath p q (setReg s i (e.eval s)) r t es) :
    SafePath p (.scalar (.assign i e) :: q) s r t es := step .assign eok tail

theorem store (off : addr.eval s ≠ 9999) (aok : SafeExpr addr s) (eok : SafeExpr e s)
    (small : addr.eval s < 33554432)
    (tail : SafePath p q (HostPort.store s (addr.eval s) (e.eval s)) r t es) :
    SafePath p (.scalar (.store addr e) :: q) s r t es := step (.store off) ⟨aok,eok,small⟩ tail

theorem port (hit : addr.eval s = 9999) (after : Nat → Nat) (aok : SafeExpr addr s)
    (eok : SafeExpr e s) (tail : SafePath p q (serve s after) r t es) :
    SafePath p (.scalar (.store addr e) :: q) s r t
      (⟨e.eval s, Isa.upd s.mem 9999 (e.eval s), after⟩ :: es) :=
  step (.port hit after) ⟨aok,eok,by rw [hit]; decide⟩ tail

theorem label (tail : SafePath p q s r t es) : SafePath p (.label x :: q) s r t es :=
  step .label trivial tail

theorem jump (defn : p = pre ++ .label x :: next) (tail : SafePath p next s r t es) :
    SafePath p (.jump x :: q) s r t es := step (.jump defn) trivial tail

theorem yes (defn : p = pre ++ .label x :: next) (hit : a.holds s = true)
    (left : SafeExpr a.lhs s) (right : SafeExpr a.rhs s) (tail : SafePath p next s r t es) :
    SafePath p (.branch a x :: q) s r t es := step (.yes defn hit) ⟨left,right⟩ tail

theorem no (miss : a.holds s = false) (left : SafeExpr a.lhs s) (right : SafeExpr a.rhs s)
    (tail : SafePath p q s r t es) :
    SafePath p (.branch a x :: q) s r t es := step (.no miss) ⟨left,right⟩ tail

end SafePath
end FormLang.Stage2.HostPort
