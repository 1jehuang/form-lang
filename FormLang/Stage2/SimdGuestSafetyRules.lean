import FormLang.Stage2.SimdGuestSafetyLower

/-! Local safety rules at the resolved cursors of slot 37. A `Guard` is
closed against *all* reachable prefixes at its ISA offset. Its inputs are
the usual lowering validity and representation facts, not a trace. -/
namespace FormLang.Stage2.SimdGuest.Safety
open NamedScalar (State Expr Line view)
open NamedControl (Cmd Test Cmp Valid Here render size offset target)
open Backend.Rv64 (ReachableSafe)
open LinuxSeed (guestWords)

private theorem next {p pre rest : Cursor} {l : Cmd 22} (eq : p = pre ++ l :: rest) :
    Here p rest ∧ offset p rest = size pre + l.width := by
  refine ⟨⟨pre ++ [l], by rw [eq,List.append_assoc]; rfl⟩,?_⟩
  rw [eq,offset,NamedControl.size_append,size]; omega

private theorem lands {p pre rest : Cursor} {x : NamedParse.Bytes} (valid : Valid p)
    (eq : p = pre ++ .label x :: rest) : target p x = offset p rest := by
  rw [(next eq).2, show (Cmd.label (n := 22) x).width = 0 by rfl, Nat.add_zero, eq]
  exact NamedControl.target_eq _ _ _ (eq ▸ valid.distinct)

def Guard (q : Cursor) (a : St) :=
  Valid B.entry → Here B.entry q → ∀ s, view 22 s = a → Fits a →
    ReachableSafe (render B.entry) guestWords (offset B.entry q) s

namespace Guard
variable {q : Cursor} {a : St} {i : Fin 22} {addr e : Expr 22 true} {x : NamedParse.Bytes}
  {l : Label} {t : Test 22}

theorem halt : Guard B.halt a := by
  intro _ _ s _ _
  have stop (p : Cursor) : offset p [] = (render p).length := by
    rw [NamedControl.length_render,offset,size,Nat.sub_zero]
  rw [B.halt,stop]
  intro pc u c i path read
  cases path with
  | refl => rw [Isa.fetch_end] at read; contradiction
  | step get _ _ => rw [Isa.fetch_end] at get; contradiction

private theorem scalar {line : Line 22} (ok : Checked line a) (tail : Guard q (line.eval a)) :
    Guard (.scalar line :: q) a := by
  rintro valid ⟨pre,eq⟩ s rfl fit
  rw [NamedControl.offset_at eq]
  apply before_line line (NamedControl.code_at eq) fit ok
  rw [← (next eq).2]
  exact @tail valid (next eq).1 _ (line.correct s).1 (fit.line ok)

theorem assign (ok : Bounded e a) (tail : Guard q (setReg a i (e.eval a))) :
    Guard (.scalar (.assign i e) :: q) a := scalar ok tail

theorem store (ok : Bounded addr a ∧ Bounded e a ∧ addr.eval a < guestWords)
    (tail : Guard q (SimdGuest.store a (addr.eval a) (e.eval a))) :
    Guard (.scalar (.store addr e) :: q) a := scalar ok tail

theorem label (tail : Guard q a) : Guard (.label x :: q) a := by
  rintro valid ⟨pre,eq⟩ s rep fit
  rw [NamedControl.offset_at eq]
  have step := (next eq).2
  change offset B.entry q = size pre at step
  rw [← step]
  exact @tail valid (next eq).1 s rep fit

theorem jump (tail : Guard l.cursor a) : Guard (.jump l.bytes :: q) a := by
  rintro valid ⟨pre,eq⟩ s rep fit
  rw [NamedControl.offset_at eq]
  apply before_edge (dest := target B.entry l.bytes) (NamedControl.code_at eq)
  rw [lands valid l.anchor]
  exact @tail valid (next l.anchor).1 s rep fit

theorem branch (ok : Bounded t.lhs a ∧ Bounded t.rhs a)
    (yes : t.holds a = true → Guard l.cursor a) (no : t.holds a = false → Guard q a) :
    Guard (.branch t l.bytes :: q) a := by
  rintro valid ⟨pre,eq⟩ s rfl fit
  rw [NamedControl.offset_at eq]
  apply before_test t (dest := target B.entry l.bytes) (NamedControl.code_at eq) fit ok
  intro u rep
  cases hit : t.holds (view 22 s) with
  | true =>
    rw [ite_eq_left rfl,lands valid l.anchor]
    exact @yes hit valid (next l.anchor).1 u rep fit
  | false =>
    rw [ite_eq_right (by decide),Nat.add_assoc]
    have step := (next eq).2
    change offset B.entry q = size pre + (t.fixed.length + 1) at step
    rw [← step]
    exact @no hit valid (next eq).1 u rep fit

/-- A failed test has already reached the end. Retain only the facts
that the actual continuing edge establishes. -/
theorem check (ok : Bounded t.lhs a ∧ Bounded t.rhs a)
    (no : t.holds a = false → Guard q a) : Guard (.branch t Label.halt.bytes :: q) a :=
  branch ok (fun _ => halt) no

theorem skip (ok : Bounded t.lhs a ∧ Bounded t.rhs a)
    (tail : Guard q a) : Guard (.branch t Label.halt.bytes :: q) a := check ok fun _ => tail

end Guard
end FormLang.Stage2.SimdGuest.Safety
