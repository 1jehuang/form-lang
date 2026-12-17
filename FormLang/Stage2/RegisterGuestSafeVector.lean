import FormLang.Stage2.RegisterGuestSafeVectorTransfer

/-!
# Guarding vector assignments in the running register assembler

Only accepted operator bytes justify stepping to another tape cell. The
operand tests then establish a node before its home field is read. Both
expression edges use the same moving frame as the statement dispatcher.
-/
namespace FormLang.Stage2.RegisterGuest.Safety.Body

variable {heap stop base : Nat} {s : St}

/-- The operand following a complement, binary operator or second shift
byte was just tested for a high tag. It cannot be the tape sentinel. -/
private theorem operand (h : Frame heap stop base s) (more : s.regs R.p + 3 ≤ stop)
    (high : 2000000 ≤ s.mem (s.regs R.p + 3)) :
    s.mem (s.regs R.p + 3) + 5 ≤ 3000000 ∧ s.regs R.p + 6 ≤ stop := by
  have after := h.step more
  exact ⟨Nat.le_trans (after.node high).2.1 h.tape.heap_hi,
    after.more (show s.mem (s.regs R.p + 3) ≠ 0 by omega)⟩

private theorem complement (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (more : s.regs R.p + 3 ≤ stop) (next : Next heap stop base) : Guard B.complement s := by
  have := h.pBound
  refine .assign (by reg_bounds) (.check ⟨trivial,trivial⟩ ?_)
  intro ok
  obtain ⟨bound,room⟩ := operand h more (Nat.le_of_not_lt (of_decide_eq_false ok))
  change Guard _ (setReg s R.name (s.mem (s.regs R.p + 3)))
  refine .skip (by reg_bounds) (.assign (by reg_bounds) (.assign (by reg_bounds) ?_))
  exact .assign trivial (.assign trivial (.jump (l := .single)
    (vector_single (h.step6 room) small next)))

private theorem vector_rhs (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (more : s.regs R.p + 3 ≤ stop) (next : Next heap stop base) : Guard B.vector_rhs s := by
  have := h.pBound
  refine .assign (by reg_bounds) (.check ⟨trivial,trivial⟩ ?_)
  intro ok
  obtain ⟨bound,room⟩ := operand h more (Nat.le_of_not_lt (of_decide_eq_false ok))
  change Guard _ (setReg s R.name (s.mem (s.regs R.p + 3)))
  refine .skip (by reg_bounds) (.assign (by reg_bounds) (.assign (by reg_bounds) ?_))
  exact .jump (l := .single) (vector_single (h.step6 room) small next)

private theorem shift (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (more : s.regs R.p + 3 ≤ stop) (nz : s.regs R.ch ≠ 0) (next : Next heap stop base) :
    Guard B.shift s := by
  have := h.pBound
  have after := h.step more
  refine .assign (by reg_bounds) (.check (by reg_bounds) ?_)
  intro ok
  have tag : s.mem (s.regs R.p + 3) = s.regs R.ch := Decidable.of_not_not (of_decide_eq_false ok)
  have room := after.more (fun z => nz (tag.symm.trans z))
  exact .skip (by reg_bounds) (.label (vector_rhs after small room next))

private theorem vector_binary (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (ch : s.regs R.ch = s.mem (s.regs R.p)) (next : Next heap stop base) :
    Guard B.vector_binary s := by
  have room {k : Nat} (eq : s.regs R.ch = k) (nz : k ≠ 0) : s.regs R.p + 3 ≤ stop :=
    h.more (fun z => nz (eq.symm.trans (ch.trans z)))
  iterate 6
    refine .assign trivial (.branch (l := .vector_rhs) ⟨trivial,trivial⟩
      (fun hit => vector_rhs h small (room (of_decide_eq_true hit) (by reg_bounds)) next)
      (fun _ => ?_))
  refine .assign trivial (.branch (l := .shift) ⟨trivial,trivial⟩ ?_ (fun _ => ?_))
  · intro hit
    have tag : s.regs R.ch = 60 := of_decide_eq_true hit
    exact shift h small (room tag (by decide)) (show s.regs R.ch ≠ 0 by omega) next
  refine .assign trivial (.check ⟨trivial,trivial⟩ ?_)
  intro ok
  have tag : s.regs R.ch = 62 := Decidable.of_not_not (of_decide_eq_false ok)
  exact .label (shift h small (room tag (by decide)) (show s.regs R.ch ≠ 0 by omega) next)

private theorem vector_operator (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (named : Node heap (s.regs R.name)) (more : s.regs R.p + 3 ≤ stop)
    (next : Next heap stop base) : Guard B.vector_operator s := by
  have := h.pBound
  have := named.2.1
  have := h.tape.heap_hi
  have after := h.step more
  refine .assign (by reg_bounds) (.assign (by reg_bounds) (.assign (by reg_bounds) ?_))
  exact .assign trivial (.assign trivial (.branch (l := .single) ⟨trivial,trivial⟩
    (fun _ => vector_single after small next) (fun _ => vector_binary after small rfl next)))

private theorem vector_address (h : Frame heap stop base s) (more : s.regs R.p + 3 ≤ stop)
    (load : ExprCut heap stop base 5) : Guard B.vector_address s := by
  have := h.pBound
  exact .assign (by reg_bounds) (.assign trivial (.jump (l := .expression) (load (h.step more) rfl)))

private theorem scalar_value (h : Frame heap stop base s) (scalar : ExprCut heap stop base 6) :
    Guard B.scalar_value s := by
  have := h.pBound
  exact .skip (by reg_bounds) (.assign trivial (.jump (l := .expression) (scalar h rfl)))

/-- Entry after loading the first RHS tag. A rejected tag need not be a
pointer and need not leave any further tape available. -/
private theorem choose (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (tag : s.regs R.name = s.mem (s.regs R.p)) (next : Next heap stop base)
    (load : ExprCut heap stop base 5) (scalar : ExprCut heap stop base 6) :
    Guard (B.vector_assignment.drop 4) s := by
  have room (nz : s.regs R.name ≠ 0) := h.more (fun z => nz (tag.trans z))
  refine .branch (l := .vector_address) ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro hit
    have eq : s.regs R.name = 91 := of_decide_eq_true hit
    exact vector_address h (room (by omega)) load
  refine .branch (l := .complement) ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro hit
    have eq : s.regs R.name = 126 := of_decide_eq_true hit
    exact complement h small (room (by omega)) next
  refine .branch (l := .scalar_value) ⟨trivial,trivial⟩ (fun _ => scalar_value h scalar)
    (fun _ => .check ⟨trivial,trivial⟩ ?_)
  intro ok
  have high : 2000000 ≤ s.regs R.name := Nat.le_of_not_lt (of_decide_eq_false ok)
  have named : Node heap (s.regs R.name) := by rw [tag] at high ⊢; exact h.node high
  have := named.2.1
  have := h.tape.heap_hi
  exact .branch (l := .scalar_value) (by reg_bounds) (fun _ => scalar_value h scalar)
    (fun _ => vector_operator h small named (room (by omega)) next)

theorem vector_assignment (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (named : Node heap (s.regs R.name)) (more : s.regs R.p + 3 ≤ stop)
    (next : Next heap stop base) (load : ExprCut heap stop base 5)
    (scalar : ExprCut heap stop base 6) : Guard B.vector_assignment s := by
  have := h.pBound
  have := named.2.1
  have := h.tape.heap_hi
  refine .assign (by reg_bounds) (.check (by reg_bounds) ?_)
  intro ok
  have eq : s.mem (s.regs R.p + 3) = 61 := Decidable.of_not_not (of_decide_eq_false ok)
  have room := (h.step more).more (show s.mem (s.regs R.p + 3) ≠ 0 by omega)
  exact .assign (by reg_bounds) (.assign (by reg_bounds)
    (choose (h.step6 room) small rfl next load scalar))

end FormLang.Stage2.RegisterGuest.Safety.Body
