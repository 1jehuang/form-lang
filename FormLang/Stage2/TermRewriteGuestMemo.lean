import FormLang.Stage2.TermGuestRun
import FormLang.Stage2.TermMemo

/-!
# The index ladder and ordered key checks in `bootstrap/term.form`

The eight rungs each compare the current `p` and subtract at most once.
The final `lift` comparison is reached even for substitution requests.
No alignment, range or noncollision assumption is needed for this prefix.
-/
namespace FormLang.Stage2.TermGuest.Rewrite
open TermMemo

private def rung (d : Fin (2^64)) (l : Label) : Cursor :=
  .branch ⟨.reg R.p, .lt, .lit d⟩ l.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit d))) ::
  .label l.bytes :: l.cursor

private theorem overwrite (s : St) (x y : Nat) :
    setReg (setReg s R.p x) R.p y = setReg s R.p y := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases h : i = R.p <;> simp [setReg,h]

private theorem runRung (s : St) (d : Fin (2^64)) (l : Label) (p : Nat) :
    Run (rung d l) (setReg s R.p p) l.cursor (setReg s R.p (below p d.val)) := by
  unfold below
  split
  · rename_i lt
    apply Run.yes (l := l) _ .refl
    exact decide_eq_true lt
  · rename_i ge
    refine Run.no ?_ (.assign (.label ?_))
    · exact decide_eq_false ge
    · change Run l.cursor (setReg (setReg s R.p p) R.p (p-d.val)) _ _
      rw [overwrite]
      exact .refl

/-- Cursor after testing whether the current row is a variable. -/
def probe : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.node) .sub (.lit 2600000))) ::
  rung 12582912 .below128

private theorem addBase (s : St) (p : Nat) :
    Run B.below1 (setReg s R.p p) B.below1.tail (setReg s R.p (p+2500100)) := by
  apply Run.assign
  change Run B.below1.tail (setReg (setReg s R.p p) R.p (p+2500100)) _ _
  rw [overwrite]
  exact .refl

private theorem locate (s : St) :
    Run probe s B.below1.tail (setReg s R.p (index (s.regs R.node))) := by
  apply Run.assign
  refine (runRung s 12582912 .below128 (s.regs R.node-2600000)).trans ?_
  refine (runRung s 6291456 .below64 _).trans ?_
  refine (runRung s 3145728 .below32 _).trans ?_
  refine (runRung s 1572864 .below16 _).trans ?_
  refine (runRung s 786432 .below8 _).trans ?_
  refine (runRung s 393216 .below4 _).trans ?_
  refine (runRung s 196608 .below2 _).trans ?_
  refine (runRung s 98304 .below1 _).trans ?_
  exact addBase s _

def key (s : St) : Key := ⟨s.regs R.node, s.regs R.sub, s.regs R.cut, s.regs R.lift⟩

def located (s : St) := setReg s R.p (index (s.regs R.node))

/-- A hit transfers the stored result to `node`. A miss retains both the
computed slot and the entire key for subsequent continuation stores. -/
theorem runProbe (s : St) :
    match lookup s.mem (key s) with
    | some r => Run probe s B.result (setReg (located s) R.node r)
    | none => Run probe s B.miss (located s) := by
  unfold lookup
  dsimp only
  by_cases n : s.mem (index (key s).node) ≠ (key s).node
  · rw [ite_eq_left n]
    refine (locate s).trans ?_
    apply Run.yes (l := .miss) _ .refl
    exact decide_eq_true n
  rw [ite_eq_right n]
  by_cases sub : s.mem (index (key s).node+1) ≠ (key s).sub
  · rw [ite_eq_left sub]
    refine (locate s).trans (.no ?_ (Run.yes (l := .miss) ?_ .refl))
    · exact decide_eq_false n
    · exact decide_eq_true sub
  rw [ite_eq_right sub]
  by_cases cut : s.mem (index (key s).node+2) ≠ (key s).cut
  · rw [ite_eq_left cut]
    refine (locate s).trans (.no ?_ (.no ?_ (Run.yes (l := .miss) ?_ .refl)))
    · exact decide_eq_false n
    · exact decide_eq_false sub
    · exact decide_eq_true cut
  rw [ite_eq_right cut]
  by_cases h : s.mem (index (key s).node+3) ≠ (key s).lift
  · rw [ite_eq_left h]
    refine (locate s).trans (.no ?_ (.no ?_ (.no ?_ (Run.yes (l := .miss) ?_ .refl))))
    · exact decide_eq_false n
    · exact decide_eq_false sub
    · exact decide_eq_false cut
    · exact decide_eq_true h
  · rw [ite_eq_right h]
    refine (locate s).trans (.no ?_ (.no ?_ (.no ?_ (.no ?_ (.assign
      (Run.jump (l := .result) .refl))))))
    · exact decide_eq_false n
    · exact decide_eq_false sub
    · exact decide_eq_false cut
    · exact decide_eq_false h

end FormLang.Stage2.TermGuest.Rewrite
