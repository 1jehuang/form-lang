import FormLang.Stage2.RegisterGuestSafeBodyFrame
import FormLang.Stage2.RegisterGuestExprStack

/-!
# Resources live while the assembler reads a scalar expression

The guest tests the code pointer at `atom`, but not at every row write.
Each saved level may still emit a load and an arithmetic row. Reserve two
rows per level and a row for a live arithmetic operator. Only the middle
word of each three-word stack slot needs a value invariant: this is the
operator which may later become an opcode in the output prefix.
-/
namespace FormLang.Stage2.RegisterGuest.Safety.Body.ExprSafety
open ExprExec (stage)

variable {heap stop base mode d sp pc op a v : Nat} {s : St} {m : Nat → Nat}

structure Stack (d sp : Nat) (m : Nat → Nat) : Prop where
  top : sp = 5200 + 3*d
  cap : d ≤ 16
  saved : ∀ i, i < d → m (5200 + 3*i + 1) ≤ 2

theorem Stack.bound (h : Stack d sp m) : sp ≤ 5248 := by
  have := h.top
  have := h.cap
  omega

theorem Stack.put (h : Stack d sp m) (away : 5248 ≤ a) : Stack d sp (Isa.upd m a v) := by
  refine ⟨h.top,h.cap,?_⟩
  intro i hi
  have := h.cap
  rw [Isa.upd, ite_eq_right (by omega)]
  exact h.saved i hi

theorem Stack.push (h : Stack d sp m) (room : sp < 5248) (small : op ≤ 2) (x y : Nat) :
    Stack (d+1) (sp+3) (Isa.upd (Isa.upd (Isa.upd m sp x) (sp+1) op) (sp+2) y) := by
  have := h.top
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  by_cases last : i = d
  · rw [last,← h.top,Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_left rfl]
    exact small
  · rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega),
        Isa.upd,ite_eq_right (by omega)]
    exact h.saved i (by omega)

theorem Stack.pop (h : Stack (d+1) sp m) : Stack d (sp-3) m ∧ m (sp-3+1) ≤ 2 := by
  have := h.top
  have := h.cap
  have eq : sp-3 = 5200 + 3*d := by omega
  refine ⟨⟨eq,by omega,fun i hi => h.saved i (by omega)⟩,?_⟩
  rw [eq]
  exact h.saved d (by omega)

structure Live (heap stop base mode d : Nat) (s : St) : Prop where
  frame : Frame heap stop base s
  stack : Stack d (s.regs R.sp) s.mem
  start : s.regs R.start ≤ 2000000
  modeEq : s.regs R.mode = mode
  opcode : s.regs R.op ≤ 2

/-- Debt in words at `combine`, discharged by closing brackets or folding
an operator. Reading another atom always encounters a fresh capacity test. -/
def Budget (pc d op : Nat) := pc + 8*d + (if op = 0 then 0 else 4) ≤ 75700

theorem Budget.low (h : Budget pc d op) : pc + 8*d ≤ 75700 :=
  Nat.le_trans (Nat.le_add_right _ _) h

theorem Budget.literal (room : pc < 75536) (cap : d ≤ 16) : Budget (pc+4) d op := by
  unfold Budget
  split <;> omega

theorem Budget.fold (h : Budget pc d op) (pending : op ≠ 0) : Budget (pc+4) d 0 := by
  unfold Budget at *
  rw [ite_eq_right pending] at h
  rw [ite_eq_left rfl]
  omega

theorem Budget.load (room : pc + 8*(d+1) ≤ 75700) : Budget (pc+4) d op := by
  unfold Budget
  split <;> omega

/-- Both arms of the destination selector complete the staged row here. -/
def publish (s : St) (dest : Nat) : St :=
  setReg (store s (s.regs R.pc+1) dest) R.pc (s.regs R.pc+4)

def push (s : St) : St :=
  let a := s.regs R.sp
  let t := store (store (store s a (s.regs R.left)) (a+1) (s.regs R.op)) (a+2) (s.regs R.dst)
  setReg t R.sp (a+3)

def pop (s : St) : St :=
  let a := s.regs R.sp - 3
  let t := setReg (setReg s R.sp a) R.left (s.mem a)
  setReg (setReg t R.op (s.mem (a+1))) R.dst (s.mem (a+2))

theorem stage_ne (s : St) {code : Nat} (x y : Nat) (safe : code ≠ 7) :
    (stage s code x y).mem (s.regs R.pc) ≠ 7 := by
  simpa [stage,store,Isa.upd] using safe

namespace Live
variable (h : Live heap stop base mode d s)
include h

theorem step (nz : s.mem (s.regs R.p) ≠ 0) :
    Live heap stop base mode d (setReg s R.p (s.regs R.p+3)) :=
  ⟨h.frame.step (h.frame.more nz),h.stack,h.start,h.modeEq,h.opcode⟩

theorem putCode (low : a < 1500000) (front : s.regs R.pc ≤ a) :
    Live heap stop base mode d (store s a v) := by
  have := h.frame.pcLo
  exact ⟨h.frame.put low (.inr front),h.stack.put (by omega),h.start,h.modeEq,h.opcode⟩

theorem stageRow (code x y : Nat) (hi : s.regs R.pc ≤ 75700) :
    Live heap stop base mode d (stage s code x y) := by
  let p := s.regs R.pc
  have one := h.putCode (a := p) (v := code) (by unfold p; omega) (Nat.le_refl _)
  have two := one.putCode (a := p+2) (v := x) (by unfold p; omega) (Nat.le_add_right _ _)
  exact two.putCode (a := p+3) (by unfold p; omega) (Nat.le_add_right _ _)

theorem publishRow (dest : Nat) (hi : s.regs R.pc ≤ 75700) (safe : s.mem (s.regs R.pc) ≠ 7) :
    Live heap stop base mode d (publish s dest) := by
  have out := h.putCode (a := s.regs R.pc+1) (v := dest) (by omega) (Nat.le_add_right _ _)
  refine ⟨out.frame.emit ?_,out.stack,h.start,h.modeEq,h.opcode⟩
  simpa [store,Isa.upd] using safe

theorem pushed (room : s.regs R.sp < 5248) : Live heap stop base mode (d+1) (push s) := by
  let a := s.regs R.sp
  have small : a+2 < 10000 := by unfold a; omega
  have one := h.frame.put (a := a) (v := s.regs R.left) (by omega) (.inl (by omega))
  have two := one.put (a := a+1) (v := s.regs R.op) (by omega) (.inl (by omega))
  have three := two.put (a := a+2) (v := s.regs R.dst) (by omega) (.inl small)
  exact ⟨three,h.stack.push room h.opcode _ _,h.start,h.modeEq,h.opcode⟩

end Live

theorem Live.popped (h : Live heap stop base mode (d+1) s) : Live heap stop base mode d (pop s) :=
  ⟨h.frame,h.stack.pop.1,h.start,h.modeEq,h.stack.pop.2⟩
end FormLang.Stage2.RegisterGuest.Safety.Body.ExprSafety
