import FormLang.Stage2.RegisterGuestWire

/-!
# Dispatch to a vector statement of the slot 8 assembler

The cursor here addresses the first token of the statement. In particular
`store_address` is common to the scalar and vector paths. Only after the
address expression is evaluated does the assembler inspect the store source.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedParse (Names Row Token)
open NamedControl (MarkedRow erase)
open NamedVector (Action Form Spells)

def vectorStart {n m} : Action n m → Cursor
  | .assign .. => B.vector_assignment
  | .store .. => B.store_address

namespace VectorExec

/-- Expose one physical token without losing the gap bit of the next one. -/
theorem uncons {ts : MarkedRow} {x : Token} {xs : Row} (spell : erase ts = x :: xs) :
    ∃ g rest, ts = (x,g) :: rest ∧ erase rest = xs := by
  obtain ⟨⟨t,g⟩, rest, rfl, rfl, tail⟩ := List.map_eq_cons_iff.mp spell
  exact ⟨g,rest,rfl,tail⟩

theorem singleton {ts : MarkedRow} {x : Token} (spell : erase ts = [x]) :
    ∃ g, ts = [(x,g)] := by
  obtain ⟨g,rest,rfl,last⟩ := uncons spell
  have : rest = [] := List.map_eq_nil_iff.mp last
  exact ⟨g, by rw [this]⟩

/-- Both physical comparisons used when the source must be a vector. -/
theorem home {d : Dict} {ns vs : Names} {m : Nat → Nat} {p : Nat}
    (sym : Symbols d ns vs m) (i : Fin vs.length) (code : m p = d (vs.get i)) :
    2000000 ≤ m p ∧ m (m p + 3) = 33 + i.val := by
  rw [code]
  exact ⟨(sym.bounds _ (sym.present _ (.inr (List.get_mem vs i)))).1, sym.vector i⟩

end VectorExec

/-- Facts needed by `next_line` and `dispatch`, derived from the marked
row and the declared bank, including exclusion of both branch keywords. -/
theorem vector_head {d : Dict} {ns vs : Names} {m : Nat → Nat} {p : Nat} {ts : MarkedRow}
    (a : Action ns.length vs.length) (sym : Symbols d ns vs m) (keys : Keys d m)
    (tape : Tape d m p (ts ++ [lf])) (form : Form ns vs ts (.vector a)) :
    m (p+1) = 0 ∧ ((m p = 91 ∧ vectorStart a = B.store_address) ∨
      (2000000 ≤ m p ∧ m (p+3) ≠ 58 ∧ m p ≠ m 1500006 ∧ m p ≠ m 1500003 ∧
        33 ≤ m (m p+3) ∧ vectorStart a = B.vector_assignment)) := by
  change Spells ns vs ts a at form
  obtain ⟨spell,tight,_⟩ := form
  cases a with
  | assign i rhs =>
    obtain ⟨g,rest,rfl,tail⟩ := VectorExec.uncons spell
    obtain ⟨_,_,rfl,_⟩ := VectorExec.uncons tail
    change g = false at tight
    subst g
    have first := tape.1.name
    have eq : m (p+3) = 61 := tape.2.1.code
    have name := (sym.bank.2.2 _ (List.get_mem vs i)).1
    obtain ⟨lo,field⟩ := VectorExec.home sym i first.1
    refine ⟨tape.1.gap, .inr ⟨lo, by omega, ?_, ?_, by omega, rfl⟩⟩
    · rw [first.1,keys.gotoKey]; exact mt (sym.name_eq first.2).mp name.2.2.2
    · rw [first.1,keys.ifKey]; exact mt (sym.name_eq first.2).mp name.2.2.1
  | store e i =>
    simp only [NamedVector.tokens, NamedVector.address, NamedParse.expression,
      List.cons_append] at spell
    obtain ⟨g,rest,rfl,_⟩ := VectorExec.uncons spell
    change g = false at tight
    subst g
    exact ⟨tape.1.gap, .inl ⟨tape.1.code,rfl⟩⟩

end FormLang.Stage2.RegisterGuest
