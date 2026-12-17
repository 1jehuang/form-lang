import FormLang.Stage2.RegisterGuestSafeBodyFrame
import FormLang.Stage2.RegisterGuestPassSlot

/-!
# Reserving vector records and scalar slots safely

A four-word record precedes even the first capacity check. Carry the
pre-record cursor in the frame until a slot pays for those four words.
The loop's actual PC guard bounds every prefix, independently of `link`.
-/
namespace FormLang.Stage2.RegisterGuest.Safety.Body

variable {heap stop base prev : Nat} {s : St}

private theorem four (h : Frame heap stop base s) (p a b c d : Nat)
    (lo : s.regs R.pc ≤ p) (hi : p + 4 ≤ 1500000) :
    Frame heap stop base (Pass.put4 s p a b c d) := by
  have h₀ := h.put (a := p) (v := a) (by omega) (.inr lo)
  have h₁ := h₀.put (a := p+1) (v := b) (by omega) (.inr (Nat.le_trans lo (Nat.le_add_right _ _)))
  have h₂ := h₁.put (a := p+2) (v := c) (by omega) (.inr (Nat.le_trans lo (Nat.le_add_right _ _)))
  exact h₂.put (by omega) (.inr (Nat.le_trans lo (Nat.le_add_right _ _)))

private def tick (s : St) : St :=
  let t := Pass.put4 s (s.regs R.pc) 5 0 0 0
  setReg (setReg t R.pc (s.regs R.pc+4)) R.link (s.regs R.link-1)

private theorem tick_frame (h : Frame heap stop base (setReg s R.cursor prev))
    (room : s.regs R.pc < 75536) : Frame heap stop base (setReg (tick s) R.cursor prev) := by
  have row := four h (s.regs R.pc) 5 0 0 0 (Nat.le_refl _) (by omega)
  have op : (Pass.put4 s (s.regs R.pc) 5 0 0 0).mem (s.regs R.pc) = 5 :=
    Pass.put4_at s _ _ _ _ _ 0 (by decide)
  exact row.emit (fun eq => (by decide : (5 : Nat) ≠ 7) (op.symm.trans eq))

private theorem paid (h : Frame heap stop base (setReg s R.cursor prev))
    (debit : s.regs R.cursor = prev + 4) (room : s.regs R.pc < 75536) :
    Frame heap stop base (tick s) := by
  have row := tick_frame h room
  have lo : 1048576 ≤ prev := h.cursorLo
  have budget : prev + 10000 ≤ 1048576 + s.regs R.pc := h.budget
  refine ⟨row.tape,row.code,row.lo,row.hi,row.aligned,row.moved,row.pcLo,row.pcAlign,
    ?_,?_,row.count⟩
  · change 1048576 ≤ s.regs R.cursor
    omega
  · change s.regs R.cursor + 10000 ≤ 1048576 + (s.regs R.pc+4)
    omega

private theorem reserved (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75800)
    (next : Next heap stop base) : Guard B.reserved s := by
  refine .branch (l := .next_line) ⟨trivial,trivial⟩ (fun _ => next h small) ?_
  exact fun _ => .assign trivial (.jump (l := .next_line) (next h small))

private theorem slot (next : Next heap stop base) (fuel : Nat)
    (h : Frame heap stop base (setReg s R.cursor prev)) (debit : s.regs R.cursor = prev + 4)
    (bound : 75536 ≤ s.regs R.pc + fuel) : Guard B.slot s := by
  induction fuel generalizing s with
  | zero => exact .yes (l := .halt) ⟨trivial,trivial⟩ (decide_eq_true bound) .halt
  | succ fuel ih =>
    refine .check ⟨trivial,trivial⟩ ?_
    intro hit
    have room : s.regs R.pc < 75536 := Nat.lt_of_not_ge (of_decide_eq_false hit)
    iterate 4 refine Guard.store (by reg_bounds) ?_
    refine .assign (by reg_bounds) (.assign ⟨trivial,trivial⟩ ?_)
    refine .branch (l := .slot) ⟨trivial,trivial⟩ ?_ ?_
    · intro _
      exact ih (s := tick s) (tick_frame h room) debit (by
        change 75536 ≤ s.regs R.pc + 4 + fuel
        omega)
    · intro _
      exact reserved (paid h debit room) (by change s.regs R.pc + 4 ≤ 75800; omega) next

/-- Includes the prefix in which the record was written but no slot fit. -/
theorem reserve (h : Frame heap stop base s) (small : s.regs R.pc ≤ 75700)
    (next : Next heap stop base) : Guard B.reserve s := by
  have := h.pBound
  have := h.cursorLo
  have := h.budget
  have record := four h (s.regs R.cursor) (s.regs R.op) (s.regs R.target)
    (s.regs R.left) (s.regs R.item) (by omega) (by omega)
  refine .skip (by reg_bounds) ?_
  iterate 4 refine Guard.store (by reg_bounds) ?_
  refine .assign (by reg_bounds) (.label ?_)
  exact slot (prev := s.regs R.cursor) next 75536 record rfl (Nat.le_add_left _ _)

/-- The declaration pass reaches the same reservation loop via VINIT. -/
theorem reserve_start (h : BodyStart heap stop s) (next : BodyCut) : Guard B.reserve s :=
  reserve (Frame.ofStart h) (Nat.le_trans h.pc_hi (by decide)) (Next.ofBody next)

end FormLang.Stage2.RegisterGuest.Safety.Body
