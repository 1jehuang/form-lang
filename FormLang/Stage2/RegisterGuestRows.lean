import FormLang.Stage2.RegisterGuestTape

/-! Normalize the lexical line breaks *only* as the guest does: discard
empty lines during scanning, keep every marked non-break, and at `parse`
append an LF exactly when the final line still holds a token. -/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Marked MarkedRow)

namespace Lexer

def emitted : Bool → MarkedRow → MarkedRow
  | _, [] => []
  | dirty, t :: ts => if t = lf then (if dirty then [lf] else []) ++ emitted false ts
    else t :: emitted true ts

def trailing : Bool → MarkedRow → Bool
  | dirty, [] => dirty
  | _, t :: ts => trailing (decide (t ≠ lf)) ts

private theorem row_aux (ts row : MarkedRow) (clean : lf ∉ row) :
    row ++ (emitted (!row.isEmpty) ts ++ (if trailing (!row.isEmpty) ts then [lf] else [])) =
      lines (NamedControl.rows (row ++ ts)) := by
  induction ts generalizing row with
  | nil =>
    simp only [emitted,trailing,List.append_nil,NamedControl.rows]
    unfold lf at clean ⊢
    rw [List.splitOn_eq_singleton clean]
    cases row <;> simp [lines,lf]
  | cons t ts ih =>
    by_cases stop : t = lf
    · subst t
      rw [emitted,ite_eq_left rfl,trailing]
      have rest := ih [] (by simp)
      change emitted false ts ++ (if trailing false ts then [lf] else []) =
        lines (NamedControl.rows ts) at rest
      change row ++ (((if !row.isEmpty then [lf] else []) ++ emitted false ts) ++
        (if trailing false ts then [lf] else [])) = _
      rw [List.append_assoc,rest]
      unfold NamedControl.rows
      unfold lf at clean ⊢
      rw [List.splitOn_append_cons_self_of_not_mem clean]
      cases row <;> simp [lines,lf]
    · have rest := ih (row ++ [t]) (by simp [clean,Ne.symm stop])
      rw [emitted,ite_eq_right stop,trailing,decide_eq_true stop]
      have full : (row ++ [t]).isEmpty = false := by simp
      simpa only [full,Bool.not_false,List.append_assoc,List.cons_append,List.nil_append] using rest

theorem rows (ts : MarkedRow) :
    emitted false ts ++ (if trailing false ts then [lf] else []) = lines (NamedControl.rows ts) :=
  row_aux ts [] (by simp)

/-- The start register is the first free token address just after a line
break. On a populated line it lies strictly below the current cursor. -/
def Line (dirty : Bool) (s : St) : Prop :=
  if dirty then s.regs R.start < s.regs R.cursor else s.regs R.start = s.regs R.cursor

end Lexer

/-- The shared cut just before the two ways of terminating a source. -/
structure Scanned (d : Dict) (ts : MarkedRow) (s : St) : Prop where
  table : Table d (s.regs R.heap) s.mem
  heap : s.regs R.heap ≤ 2655485
  keys : Keys d s.mem
  split : s.mem 524285 = 0
  total : s.mem 524287 = 0
  cursor : s.regs R.cursor = 1500012 + 3 * (Lexer.emitted false ts).length
  room : s.regs R.cursor + 3 < 2000000
  tape : Tape d s.mem 1500012 (Lexer.emitted false ts)
  line : Lexer.Line (Lexer.trailing false ts) s

end FormLang.Stage2.RegisterGuest
