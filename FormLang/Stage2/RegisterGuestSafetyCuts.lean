import FormLang.Stage2.RegisterGuestSafetyRules

/-!
# Bounds-only interfaces between the assembler passes

Only aligned tape tags are potential pointers. In particular the third
word of a numeral can be any unsigned word. The code invariant similarly
restricts only the name field of a symbolic jump. These predicates require
neither a particular parse nor a successful compile.
-/
namespace FormLang.Stage2.RegisterGuest.Safety

def Node (heap a : Nat) := 2000000 ≤ a ∧ a + 5 ≤ heap ∧ a % 5 = 0

def Labels (heap : Nat) (m : Nat → Nat) := ∀ a, Node heap a → m (a+4) ≤ 75536

def Rows (heap pc : Nat) (m : Nat → Nat) :=
  ∀ a, 10000 ≤ a → a < pc → a % 4 = 0 → m a = 7 → m (a+1) = 0 ∨ Node heap (m (a+1))

structure TapeBounds (heap stop : Nat) (m : Nat → Nat) : Prop where
  heap_hi : heap ≤ 3000000
  stop_lo : 1500012 ≤ stop
  stop_hi : stop < 2000000
  align : stop % 3 = 0
  zero : m stop = 0
  goto_ne : m 1500006 ≠ 0
  tags : ∀ p, 1500012 ≤ p → p < stop → p % 3 = 0 → 2000000 ≤ m p → Node heap (m p)
  labels : Labels heap m

structure DeclStart (heap stop : Nat) (s : St) : Prop where
  tape : TapeBounds heap stop s.mem
  p : s.regs R.p = 1500012
  registers_ne : s.mem 1500000 ≠ 0
  vectors_ne : s.mem 1500009 ≠ 0

structure BodyStart (heap stop : Nat) (s : St) : Prop where
  tape : TapeBounds heap stop s.mem
  code : Rows heap (s.regs R.pc) s.mem
  lo : 1500012 ≤ s.regs R.p
  hi : s.regs R.p ≤ stop
  align : s.regs R.p % 3 = 0
  pc_lo : 10000 ≤ s.regs R.pc
  pc_hi : s.regs R.pc ≤ 75536
  pc_align : s.regs R.pc % 4 = 0
  cursor : 1048576 ≤ s.regs R.cursor
  space : s.regs R.cursor + 10000 ≤ 1048576 + s.regs R.pc
  count : s.regs R.count ≤ 26

structure FinishStart (heap : Nat) (s : St) : Prop where
  heap_hi : heap ≤ 3000000
  labels : Labels heap s.mem
  code : Rows heap (s.regs R.pc) s.mem
  pc_lo : 10000 ≤ s.regs R.pc
  pc_hi : s.regs R.pc ≤ 75536
  pc_align : s.regs R.pc % 4 = 0
  cursor : 1048576 ≤ s.regs R.cursor
  space : s.regs R.cursor ≤ 1200000

def DeclCut := ∀ {heap stop s}, DeclStart heap stop s → Guard B.declaration s
def BodyCut := ∀ {heap stop s}, BodyStart heap stop s → Guard B.next_line s
def FinishCut := ∀ {heap s}, FinishStart heap s → Guard B.finish s

variable {m : Nat → Nat} {heap stop a v pc : Nat}

theorem Labels.put (h : Labels heap m) (low : a < 2000000) : Labels heap (Isa.upd m a v) := by
  intro b hb
  have := hb.1
  rw [Isa.upd,ite_eq_right (by omega)]
  exact h b hb

theorem TapeBounds.put (h : TapeBounds heap stop m) (low : a < 1500000) :
    TapeBounds heap stop (Isa.upd m a v) := by
  have := h.stop_lo
  refine ⟨h.heap_hi,h.stop_lo,h.stop_hi,h.align,?_,?_,?_,h.labels.put (by omega)⟩
  · rw [Isa.upd,ite_eq_right (by omega),h.zero]
  · rw [Isa.upd,ite_eq_right (by omega)]; exact h.goto_ne
  · intro p lo hi align
    rw [Isa.upd,ite_eq_right (by omega)]
    exact h.tags p lo hi align

private theorem TapeBounds.node_put (h : TapeBounds heap stop m) (above : 2000000 ≤ a)
    (ok : Labels heap (Isa.upd m a v)) : TapeBounds heap stop (Isa.upd m a v) := by
  have := h.stop_hi
  refine ⟨h.heap_hi,h.stop_lo,h.stop_hi,h.align,?_,?_,?_,ok⟩
  · rw [Isa.upd,ite_eq_right (by omega),h.zero]
  · rw [Isa.upd,ite_eq_right (by omega)]; exact h.goto_ne
  · intro p lo hi align
    rw [Isa.upd,ite_eq_right (by omega)]
    exact h.tags p lo hi align

theorem TapeBounds.label (h : TapeBounds heap stop m) (node : Node heap a) (small : v ≤ 75536) :
    TapeBounds heap stop (Isa.upd m (a+4) v) := by
  have := node.1
  apply h.node_put (by omega)
  intro b hb
  unfold Isa.upd; split
  · exact small
  · exact h.labels b hb

theorem TapeBounds.bind (h : TapeBounds heap stop m) (node : Node heap a) :
    TapeBounds heap stop (Isa.upd m (a+3) v) := by
  have := node.1
  apply h.node_put (by omega)
  intro b hb
  have := node.2.2
  have := hb.2.2
  rw [Isa.upd,ite_eq_right (by omega)]
  exact h.labels b hb

theorem Rows.put (h : Rows heap pc m) (away : a < 10000 ∨ pc ≤ a) (align : pc % 4 = 0) :
    Rows heap pc (Isa.upd m a v) := by
  intro p lo hi ha
  rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]
  exact h p lo hi ha

end FormLang.Stage2.RegisterGuest.Safety
