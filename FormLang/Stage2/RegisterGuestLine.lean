import FormLang.Stage2.RegisterGuestWire

/-! Unified first-pass postcondition for each non-label statement of
registers.form. Tokens are triples. Scalar and reserved ISA words grow
at pc, and vector metadata grows separately at cursor. The stack, code
and metadata spans are the only memory exceptions. -/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (MarkedRow)
open SelfHost

structure Emitted (s t : St) (ts : MarkedRow) (code ws : List Nat) : Prop where
  p : t.regs R.p = s.regs R.p + 3 * ts.length
  pc : t.regs R.pc = s.regs R.pc + code.length
  cursor : t.regs R.cursor = s.regs R.cursor + ws.length
  count : t.regs R.count = s.regs R.count
  gap : t.regs R.gap = s.regs R.gap
  rows : At t.mem (s.regs R.pc) code
  records : At t.mem (s.regs R.cursor) ws
  same : ∀ i, (i < 5200 ∨ 5248 ≤ i) → (i < s.regs R.pc ∨ t.regs R.pc ≤ i) →
    (i < s.regs R.cursor ∨ t.regs R.cursor ≤ i) → t.mem i = s.mem i

variable {s t : St} {ts : MarkedRow} {code ws : List Nat}

theorem Emitted.above (out : Emitted s t ts code ws) (pc : t.regs R.pc ≤ 1500000)
    (cursor : t.regs R.cursor ≤ 1500000) (i : Nat) (hi : 1500000 ≤ i) : t.mem i = s.mem i :=
  out.same i (.inr (by omega)) (.inr (by omega)) (.inr (by omega))

theorem Emitted.scalar {d : Dict} {ns vs : NamedParse.Names} (out : Emitted s t ts code ws)
    (pc : t.regs R.pc ≤ 1500000) (cursor : t.regs R.cursor ≤ 1500000)
    (sym : Symbols d ns vs s.mem) : Symbols d ns vs t.mem := by
  refine { sym with home := ?_ }
  intro x ok
  exact (out.above pc cursor _ (by have := sym.bounds x ok; omega)).trans (sym.home x ok)

end FormLang.Stage2.RegisterGuest
