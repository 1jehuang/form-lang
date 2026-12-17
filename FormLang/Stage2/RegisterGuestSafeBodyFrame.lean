import FormLang.Stage2.RegisterGuestSafetyCuts

/-!
# A moving frame for the register assembler's statement loop

`base` is the tape position at the last `next_line`. Every back edge has
consumed at least the line feed. Inside one statement the code pointer may
pass 75536, for example when reducing several pending operators. Such a
pointer fails the real guest check on re-entry, before reaching `finish`.
-/
namespace FormLang.Stage2.RegisterGuest.Safety

variable {heap stop base pc : Nat} {s : St} {m : Nat → Nat}

/-- Advancing the code frontier exposes only the newly written row. -/
theorem Rows.extend (rows : Rows heap pc m) (aligned : pc % 4 = 0)
    (row : m pc = 7 → m (pc+1) = 0 ∨ Node heap (m (pc+1))) : Rows heap (pc+4) m := by
  intro a lo hi ha
  by_cases old : a < pc
  · exact rows a lo old ha
  have same : a = pc := by omega
  subst a
  exact row

namespace Body

/-- Auxiliary registers can change freely. Only these fields are live
across the expression, branch and vector writers. -/
structure Limits (heap stop base p pc cursor count : Nat) (m : Nat → Nat) : Prop where
  tape : TapeBounds heap stop m
  code : Rows heap pc m
  lo : 1500012 ≤ p
  hi : p ≤ stop
  aligned : p % 3 = 0
  moved : base < p
  pcLo : 10000 ≤ pc
  pcAlign : pc % 4 = 0
  cursorLo : 1048576 ≤ cursor
  budget : cursor + 10000 ≤ 1048576 + pc
  count : count ≤ 26

abbrev Frame (heap stop base : Nat) (s : St) :=
  Limits heap stop base (s.regs R.p) (s.regs R.pc) (s.regs R.cursor) (s.regs R.count) s.mem

def Next (heap stop base : Nat) := ∀ {s}, Frame heap stop base s →
  s.regs R.pc ≤ 75800 → Guard B.next_line s

def ResultCut (heap stop base mode : Nat) := ∀ {s}, Frame heap stop base s →
  s.regs R.pc ≤ 75700 → s.regs R.start ≤ 2000000 → s.regs R.mode = mode → Guard B.result s

def ExprCut (heap stop base mode : Nat) := ∀ {s}, Frame heap stop base s →
  s.regs R.mode = mode → Guard B.expression s

namespace Frame

theorem ofStart (h : BodyStart heap stop s) : Frame heap stop 0 s :=
  ⟨h.tape,h.code,h.lo,h.hi,h.align,Nat.lt_of_lt_of_le (by decide) h.lo,
    h.pc_lo,h.pc_align,h.cursor,h.space,h.count⟩

variable (h : Frame heap stop base s)
include h

theorem start (small : s.regs R.pc ≤ 75536) : BodyStart heap stop s :=
  ⟨h.tape,h.code,h.lo,h.hi,h.aligned,h.pcLo,small,h.pcAlign,h.cursorLo,h.budget,h.count⟩

theorem pBound : s.regs R.p < 2000000 := Nat.lt_of_le_of_lt h.hi h.tape.stop_hi

theorem more (nz : s.mem (s.regs R.p) ≠ 0) : s.regs R.p + 3 ≤ stop := by
  have ne : s.regs R.p ≠ stop := fun eq => nz (eq ▸ h.tape.zero)
  have := h.hi
  have := h.aligned
  have := h.tape.align
  omega

theorem node (high : 2000000 ≤ s.mem (s.regs R.p)) : Node heap (s.mem (s.regs R.p)) := by
  have := h.more (by omega)
  exact h.tape.tags _ h.lo (by omega) h.aligned high

theorem step (room : s.regs R.p + 3 ≤ stop) :
    Frame heap stop base (setReg s R.p (s.regs R.p + 3)) := by
  have aligned := h.aligned
  refine ⟨h.tape,h.code,Nat.le_trans h.lo (Nat.le_add_right _ _),room,?_,
    Nat.lt_of_lt_of_le h.moved (Nat.le_add_right _ _),h.pcLo,h.pcAlign,h.cursorLo,h.budget,h.count⟩
  change (s.regs R.p + 3) % 3 = 0
  omega

theorem step6 (room : s.regs R.p + 6 ≤ stop) :
    Frame heap stop base (setReg s R.p (s.regs R.p + 6)) :=
  (h.step (by omega)).step room

theorem put {a v : Nat} (low : a < 1500000) (away : a < 10000 ∨ s.regs R.pc ≤ a) :
    Frame heap stop base (store s a v) :=
  ⟨h.tape.put low,h.code.put away h.pcAlign,h.lo,h.hi,h.aligned,h.moved,h.pcLo,h.pcAlign,
    h.cursorLo,h.budget,h.count⟩

theorem advance (row : s.mem (s.regs R.pc) = 7 → s.mem (s.regs R.pc+1) = 0 ∨
    Node heap (s.mem (s.regs R.pc+1))) : Frame heap stop base (setReg s R.pc (s.regs R.pc+4)) := by
  have := h.pcAlign
  have := h.budget
  refine ⟨h.tape,h.code.extend h.pcAlign row,h.lo,h.hi,h.aligned,h.moved,
    Nat.le_trans h.pcLo (Nat.le_add_right _ _),?_,h.cursorLo,?_,h.count⟩
  · change (s.regs R.pc + 4) % 4 = 0
    omega
  · change s.regs R.cursor + 10000 ≤ 1048576 + (s.regs R.pc + 4)
    omega

theorem emit (op : s.mem (s.regs R.pc) ≠ 7) :
    Frame heap stop base (setReg s R.pc (s.regs R.pc+4)) :=
  h.advance fun eq => False.elim (op eq)

/-- Crossing the frontier in the middle of a statement cannot lead to
publication. The next header reads a bounded tag, then stops. -/
theorem full (limit : 75536 ≤ s.regs R.pc) : Guard B.next_line s := by
  have := h.pBound
  exact .skip (by reg_bounds) (.assign (by reg_bounds)
    (.yes (l := .halt) ⟨trivial,trivial⟩ (decide_eq_true limit) .halt))

end Frame

theorem Next.ofBody (next : BodyCut) : Next heap stop base := by
  intro s h _
  by_cases small : s.regs R.pc ≤ 75536
  · exact next (h.start small)
  · exact h.full (by omega)

end Body
end FormLang.Stage2.RegisterGuest.Safety
