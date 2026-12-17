import FormLang.Stage2.RegisterGuestSafeVectorReserve

/-!
# Safety of the vector transfer and broadcast continuations

`start` bounds the lookback into the address expression. Its literal
payload, if any, need not itself be a valid address: the assembler only
compares it. The larger advance over `= source` is confined to stores.
-/
namespace FormLang.Stage2.RegisterGuest.Safety.Body

variable {heap stop base : Nat} {s : St}

private theorem memory_op (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (next : Next heap stop base) : Guard B.memory_op s :=
  .assign trivial (.assign trivial (.label (reserve h small next)))

private theorem checked (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (more : s.regs R.p + 3 ≤ stop) (extra : s.regs R.op ≠ 20 → s.regs R.p + 9 ≤ stop)
    (next : Next heap stop base) : Guard B.checked s := by
  have := h.pBound
  have after := h.step more
  refine .assign (by reg_bounds) (.branch (l := .memory_op) ⟨trivial,trivial⟩
    (fun _ => memory_op after small next) ?_)
  intro miss
  have room := extra (of_decide_eq_false miss)
  exact .assign (by reg_bounds) (.label (memory_op (after.step6 room) small next))

private theorem transfer (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (start : s.regs R.start ≤ 2000000) (more : s.regs R.p + 3 ≤ stop)
    (extra : s.regs R.op ≠ 20 → s.regs R.p + 9 ≤ stop) (next : Next heap stop base) :
    Guard B.transfer s := by
  have done := checked h small more extra next
  refine .branch (l := .checked) (by reg_bounds) (fun _ => done) ?_
  intro _
  refine .branch (l := .checked) (by reg_bounds) (fun _ => done) ?_
  intro _
  have lit := checked (s := setReg s R.val (s.mem (s.regs R.start + 2))) h small more extra next
  refine .assign (by reg_bounds) (.skip ⟨trivial,trivial⟩ ?_)
  exact .branch (l := .checked) ⟨trivial,trivial⟩ (fun _ => lit)
    (fun _ => .skip ⟨trivial,trivial⟩ (.label lit))

theorem vector_store (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (start : s.regs R.start ≤ 2000000) (named : Node heap (s.regs R.name))
    (more : s.regs R.p + 9 ≤ stop) (next : Next heap stop base) : Guard B.vector_store s := by
  have := named.2.1
  have := h.tape.heap_hi
  have first : s.regs R.p + 3 ≤ stop := by omega
  exact .assign (by reg_bounds) (.assign trivial (.label
    (transfer h small start first (fun _ => more) next)))

theorem vector_load (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (start : s.regs R.start ≤ 2000000) (next : Next heap stop base) : Guard B.vector_load s := by
  have := h.pBound
  refine .check (by reg_bounds) ?_
  intro ok
  have close : s.mem (s.regs R.p) = 93 := Decidable.of_not_not (of_decide_eq_false ok)
  have more := h.more (by omega)
  exact .assign trivial (.jump (l := .transfer)
    (transfer h small start more (fun ne => False.elim (ne rfl)) next))

theorem vector_single (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (next : Next heap stop base) : Guard B.single s :=
  .assign trivial (.jump (l := .reserve) (reserve h small next))

theorem broadcast (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (next : Next heap stop base) : Guard B.broadcast s :=
  .assign trivial (.assign trivial (.label (vector_single h small next)))

end FormLang.Stage2.RegisterGuest.Safety.Body
