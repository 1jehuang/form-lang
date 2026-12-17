import FormLang.Stage2.RegisterGuestPassSymbols
import FormLang.Stage2.NamedParseExpr

/-!
# The expression cut of the running register assembler

`expression` starts on the first token of the scalar operand, not on the
preceding `=` or `[`. The first unconsumed token stays at `p`. An outer
assignment binds the final row directly to its target, or materializes a
copy. Other calls leave the source and next available temporary live.

These are named paths. In particular the input bounds on the row pointer
are caller obligations, not claims about the size of an arbitrary file.
-/
namespace FormLang.Stage2.RegisterGuest
open Isa SelfHost NamedScalar
open NamedControl (MarkedRow erase)
open NamedParse (Names expression)

/-- The six operand return labels. Mode zero is the assignment path. -/
def exprExit : Nat → Cursor
  | 1 => B.address
  | 2 => B.store
  | 3 => B.comparison
  | 4 => B.test
  | 5 => B.vector_load
  | 6 => B.broadcast
  | _ => B.next_line

/-- Neither the trie nor the tape is scratch. Even inside the code area
only the exact interval of emitted rows can have changed. -/
structure ExprPost (s t : St) (ts : MarkedRow) (bs : List Basic) : Prop where
  p : t.regs R.p = s.regs R.p + 3*ts.length
  start : t.regs R.start = s.regs R.p
  sp : t.regs R.sp = 5200
  pc : t.regs R.pc = s.regs R.pc + 4*bs.length
  code : At t.mem (s.regs R.pc) (assemble (bs.map Instr.basic))
  same : ∀ i, (i < 5200 ∨ 5248 ≤ i) → (i < s.regs R.pc ∨ t.regs R.pc ≤ i) → t.mem i = s.mem i
  regs : ∀ r, r ∉ [R.p,R.start,R.pc,R.tmp,R.sp,R.left,R.op,R.item,R.dst] → t.regs r = s.regs r

namespace ExprPost
variable {s t : St} {ts : MarkedRow} {bs : List Basic}

theorem mode (h : ExprPost s t ts bs) : t.regs R.mode = s.regs R.mode := h.regs _ (by decide)
theorem target (h : ExprPost s t ts bs) : t.regs R.target = s.regs R.target := h.regs _ (by decide)
theorem cmp (h : ExprPost s t ts bs) : t.regs R.cmp = s.regs R.cmp := h.regs _ (by decide)
theorem count (h : ExprPost s t ts bs) : t.regs R.count = s.regs R.count := h.regs _ (by decide)
theorem cursor (h : ExprPost s t ts bs) : t.regs R.cursor = s.regs R.cursor := h.regs _ (by decide)
theorem gap (h : ExprPost s t ts bs) : t.regs R.gap = s.regs R.gap := h.regs _ (by decide)
theorem name (h : ExprPost s t ts bs) : t.regs R.name = s.regs R.name := h.regs _ (by decide)

end ExprPost

/-- Statement callers can use this signature before specializing the
assignment cut to a particular scalar declaration and token fragment. -/
def ExprAssign : Prop := ∀ {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow}
    (dst : Fin ns.length) (e : Expr ns.length true),
    Symbols d ns vs s.mem → Tape d s.mem (s.regs R.p) ts → erase ts = expression ns e →
    1500000 ≤ s.regs R.p → 10000 ≤ s.regs R.pc →
    s.regs R.pc + 4*(Line.assign dst e).expand.code.length < 75536 →
    s.regs R.tmp = ns.length → s.regs R.mode = 0 → s.regs R.target = dst.val →
    s.mem (s.regs R.p + 3*ts.length) = 10 → (Line.assign dst e).expand.ok = true →
    ∃ t, Run B.expression s B.next_line t ∧ ExprPost s t ts (Line.assign dst e).expand.code

/-- Stopping the left fold requires lookahead, not an assumption that
some particular parser has already traversed this part of the tape. -/
def ExprOperand : Prop := ∀ {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow}
    (e : Expr ns.length true) (base m : Nat),
    Symbols d ns vs s.mem → Tape d s.mem (s.regs R.p) ts → erase ts = expression ns e →
    1500000 ≤ s.regs R.p → 10000 ≤ s.regs R.pc →
    s.regs R.pc + 4*(e.expand base base 0).code.length < 75536 →
    s.regs R.tmp = base → s.regs R.mode = m → 1 ≤ m ∧ m ≤ 6 →
    s.mem (s.regs R.p + 3*ts.length) ≠ 43 ∧ s.mem (s.regs R.p + 3*ts.length) ≠ 45 →
    (e.expand base base 0).ok = true →
    ∃ t, Run B.expression s (exprExit m) t ∧ ExprPost s t ts (e.expand base base 0).code ∧
      t.regs R.left = (e.expand base base 0).src ∧ t.regs R.tmp = (e.expand base base 0).next

end FormLang.Stage2.RegisterGuest
