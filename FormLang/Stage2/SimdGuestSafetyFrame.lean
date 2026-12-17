import FormLang.Stage2.SimdGuestSafetyFinish

/-! The record loop counts old ISA rows. Validation can advance several
old rows while emitting one compact record. `base` remembers the incoming
PC, so every back edge after emission goes to a strictly larger old PC.
Only the small field/opcode table slices need a memory invariant. -/
namespace FormLang.Stage2.SimdGuest.Safety

/-- The five regions read when assembling an instruction word. -/
def Field (a : Nat) :=
  (8950000 ≤ a ∧ a < 8950016) ∨ (8950100 ≤ a ∧ a < 8950116) ∨
  (8950200 ≤ a ∧ a < 8950216) ∨ (8950300 ≤ a ∧ a < 8950327) ∨
  (8950422 ≤ a ∧ a < 8950430)

def Lookup (m : Nat → Nat) := ∀ a, Field a → m a < 2^32

theorem Lookup.put {m : Nat → Nat} {a v} (small : Lookup m)
    (away : a < 8950000 ∨ 8950500 ≤ a) : Lookup (Isa.upd m a v) := by
  intro i hi
  have ne : i ≠ a := by unfold Field at hi; omega
  rw [Isa.upd,ite_eq_right ne]
  exact small i hi

/-- These registers are fixed throughout the first pass. -/
structure Limits (image body stop table n : Nat) : Prop where
  image_hi : image ≤ 8900000
  body_le : body ≤ stop
  stop_hi : stop ≤ 8900000
  span : stop ≤ body + 241664
  table_hi : table ≤ 8900000
  groups : n ≤ 16

abbrev Layout (s : St) := Limits (s.regs R.image) (s.regs R.body) (s.regs R.end)
  (s.regs R.table) (s.regs R.n)

/-- Moving cursors. The number of consumed words plus remaining words
never exceeds 65536, including between iterations of `validate`. -/
structure Cursors (plan image rv stop src body row pc out : Nat) : Prop where
  plan_le : plan ≤ image
  rv_le : rv ≤ stop
  src_le : src ≤ body
  remaining : body + 4 * pc ≤ src + 65536
  row_le : row ≤ pc
  output : out = 9000000 + 4 * row

abbrev Moving (s : St) := Cursors (s.regs R.plan) (s.regs R.image) (s.regs R.rv)
  (s.regs R.end) (s.regs R.src) (s.regs R.body) (s.regs R.row) (s.regs R.pc) (s.regs R.out)

def Loop (s : St) := Layout s ∧ Moving s ∧ Lookup s.mem

def Active (base : Nat) (s : St) :=
  Loop s ∧ base ≤ s.regs R.pc ∧ s.regs R.src + 4 ≤ s.regs R.body

def Emits (base : Nat) := ∀ {s}, Active base s → Guard B.emit s

variable {s : St} {base : Nat}

theorem Loop.pc (h : Loop s) : s.regs R.pc ≤ 16384 := by
  have := h.2.1.src_le
  have := h.2.1.remaining
  omega

theorem Loop.rv (h : Loop s) : s.regs R.rv ≤ 8900000 :=
  Nat.le_trans h.2.1.rv_le h.1.stop_hi

theorem Loop.src (h : Loop s) : s.regs R.src ≤ 8900000 :=
  Nat.le_trans h.2.1.src_le (Nat.le_trans h.1.body_le h.1.stop_hi)

theorem Loop.plan (h : Loop s) : s.regs R.plan ≤ 8900000 :=
  Nat.le_trans h.2.1.plan_le h.1.image_hi

theorem Loop.put (h : Loop s) {a v : Nat} (away : a < 8950000 ∨ 8950500 ≤ a) :
    Loop (store s a v) := ⟨h.1,h.2.1,h.2.2.put away⟩

theorem Active.put (h : Active base s) {a v : Nat} (low : a < 8950000) :
    Active base (store s a v) := ⟨h.1.put (.inl low),h.2⟩

theorem Active.move (h : Active base s) (endOk : s.regs R.rv + s.regs R.width ≤ s.regs R.end) :
    Active base (setReg s R.rv (s.regs R.rv + s.regs R.width)) := by
  have c := h.1.2.1
  exact ⟨⟨h.1.1,⟨c.plan_le,endOk,c.src_le,c.remaining,c.row_le,c.output⟩,h.1.2.2⟩,h.2⟩

theorem Active.read_plan (h : Active base s) (more : s.regs R.plan + 4 ≤ s.regs R.image) :
    Active base (setReg s R.plan (s.regs R.plan + 4)) := by
  have c := h.1.2.1
  exact ⟨⟨h.1.1,⟨more,c.rv_le,c.src_le,c.remaining,c.row_le,c.output⟩,h.1.2.2⟩,h.2⟩

/-- Validation consumes another old row but writes no compact row yet. -/
def advanceOld (s : St) := setReg (setReg s R.src (s.regs R.src + 4)) R.pc (s.regs R.pc + 1)

theorem Active.advance (h : Active base s) :
    Loop (advanceOld s) ∧ base ≤ (advanceOld s).regs R.pc := by
  have c := h.1.2.1
  refine ⟨⟨h.1.1,⟨c.plan_le,c.rv_le,h.2.2,?_,Nat.le_succ_of_le c.row_le,c.output⟩,
    h.1.2.2⟩,Nat.le_succ_of_le h.2.1⟩
  change s.regs R.body + 4 * (s.regs R.pc + 1) ≤ s.regs R.src + 4 + 65536
  have := c.remaining
  omega

end FormLang.Stage2.SimdGuest.Safety
