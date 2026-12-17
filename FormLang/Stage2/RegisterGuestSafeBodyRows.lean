import FormLang.Stage2.RegisterGuestSafeBodyFrame
import FormLang.Stage2.RegisterGuestPassSlot

/-! A completed code row is four actual stores. Only symbolic jumps
carry a pointer in their first operand. All other operands, including
those written by a store or a copy, may be arbitrary register values. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Body

variable {heap stop base : Nat} {s : St}

def appendRow (s : St) (op a b c : Nat) :=
  setReg (Pass.put4 s (s.regs R.pc) op a b c) R.pc (s.regs R.pc + 4)

theorem Frame.row (h : Frame heap stop base s) (op a b c : Nat)
    (small : s.regs R.pc ≤ 75800) (safe : op = 7 → a = 0 ∨ Node heap a) :
    Frame heap stop base (appendRow s op a b c) := by
  let p := s.regs R.pc
  have first := h.put (a := p) (v := op) (by unfold p; omega) (.inr (Nat.le_refl _))
  have second := first.put (a := p+1) (v := a) (by unfold p; omega) (.inr (Nat.le_add_right _ _))
  have third := second.put (a := p+2) (v := b) (by unfold p; omega) (.inr (Nat.le_add_right _ _))
  have fourth := third.put (a := p+3) (v := c) (by unfold p; omega) (.inr (Nat.le_add_right _ _))
  refine fourth.advance ?_
  change (Pass.put4 s p op a b c).mem p = 7 → (Pass.put4 s p op a b c).mem (p+1) = 0 ∨
    Node heap ((Pass.put4 s p op a b c).mem (p+1))
  simpa [Pass.put4,store,Isa.upd] using safe

/-- No row-space assumption at `jump_row`: after a pending expression
or a test the PC may already have crossed the capacity threshold. -/
private theorem jump_row (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75796)
    (named : Node heap (s.regs R.name)) (room : s.regs R.p + 3 ≤ stop)
    (next : Next heap stop base) : Guard B.jump_row s := by
  have := h.pBound
  have out := h.row 7 (s.regs R.name) 0 0 (by omega) (fun _ => .inr named)
  iterate 4 refine .store (by reg_bounds) ?_
  refine .assign (by reg_bounds) (.assign (by reg_bounds)
    (.jump (l := .next_line) (next (out.step room) ?_)))
  change s.regs R.pc + 4 ≤ 75800
  omega

/-- The jump name is a tag read after the current `goto` token. -/
theorem jump (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75796)
    (room : s.regs R.p + 3 ≤ stop) (next : Next heap stop base) : Guard B.jump s := by
  have := h.pBound
  have after := h.step room
  refine .assign (by reg_bounds) (.assign (by reg_bounds) (.check ⟨trivial,trivial⟩ ?_))
  intro hit
  have high : 2000000 ≤ s.mem (s.regs R.p+3) := Nat.le_of_not_lt (of_decide_eq_false hit)
  refine .skip (by reg_bounds) (jump_row after small (after.node high) ?_ next)
  exact after.more (show s.mem (s.regs R.p+3) ≠ 0 by omega)

theorem store_result (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (next : Next heap stop base) : Guard B.store s := by
  have out := h.row 4 (s.regs R.target) (s.regs R.left) 0 (by omega) (by simp)
  iterate 4 refine .store (by reg_bounds) ?_
  refine .assign (by reg_bounds) (.jump (l := .next_line) (next out ?_))
  change s.regs R.pc + 4 ≤ 75800
  omega

theorem copy (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (next : Next heap stop base) : Guard B.copy s := by
  have first := h.row 0 (s.regs R.tmp) 0 0 (by omega) (by simp)
  have out := first.row 1 (s.regs R.target) (s.regs R.left) (s.regs R.tmp)
    (by change s.regs R.pc + 4 ≤ 75800; omega) (by simp)
  refine .skip ⟨trivial,trivial⟩ ?_
  iterate 8 refine .store (by reg_bounds) ?_
  refine .assign (by reg_bounds) (.jump (l := .next_line) (next out ?_))
  change s.regs R.pc + 8 ≤ 75800
  omega

end FormLang.Stage2.RegisterGuest.Safety.Body
