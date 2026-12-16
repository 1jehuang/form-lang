import FormLang.Stage2.SimdGuestFrame

/-! The three straight-line segments around the scalar and vector subpaths of
slot 37. The table load and the source loads see the memory *after* marking
this old PC. The final jump returns to the very same record cursor. -/
namespace FormLang.Stage2.SimdGuest.Record
open SelfHost SelfHost.Stage1

variable {s : St}

/-- Fetch a whole ISA record, retaining the otherwise unused fields. -/
theorem encoded {m base C j ins} (data : At m base (Isa.assemble C)) (hit : C[j]? = some ins) :
    At m (base + 4 * j) (Isa.encode ins) := by
  intro k hk
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have slot := Simd.Relocation.flat_slot Isa.encode hit hk
  change (Isa.assemble C)[(Isa.assemble (C.take j)).length + k]? = _ at slot
  rw [Isa.assemble_length, List.length_take_of_le (Nat.le_of_lt lt),
    List.getElem?_eq_getElem hk] at slot
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp slot
  rw [Nat.add_assoc, data _ bound, eq]

def mark (s : St) : St := store s (8900000 + s.regs R.pc) (s.regs R.row + 1)

theorem mark_run (table : (mark s).mem (s.regs R.table + s.regs R.pc) =
    5248000 + s.regs R.rv - s.regs R.body) :
    Run B.record s (if s.regs R.src = s.regs R.body then B.finish else B.read) (mark s) := by
  apply Run.store
  apply Run.no
  · exact decide_eq_false (fun ne => ne table)
  split
  · rename_i done
    exact Run.yes (l := .finish) (decide_eq_true done) Run.refl
  · rename_i more
    exact Run.no (decide_eq_false more) Run.refl

def load (s : St) : St :=
  let t := setReg s R.op (s.mem (s.regs R.src))
  let t := setReg t R.d (s.mem (s.regs R.src + 1))
  let t := setReg t R.a (s.mem (s.regs R.src + 2))
  setReg t R.b (s.mem (s.regs R.src + 3))

theorem load_run (rv : s.regs R.rv < s.regs R.end) (src : s.regs R.src + 4 ≤ s.regs R.body) :
    Run B.read s (if (load s).regs R.op = 5 then B.vector else B.scalar) (load s) := by
  apply Run.no
  · exact decide_eq_false (Nat.not_le.mpr rv)
  apply Run.no
  · exact decide_eq_false (Nat.not_lt.mpr src)
  apply Run.assign
  apply Run.assign
  apply Run.assign
  apply Run.assign
  split
  · rename_i fence
    exact Run.yes (l := .vector) (decide_eq_true fence) Run.refl
  · rename_i scalar
    exact Run.no (decide_eq_false scalar) Run.refl

/-- The four stores happen before advancing any of the four cursors. -/
def emit (s : St) : St :=
  let t := store s (s.regs R.out) (s.regs R.op)
  let t := store t (s.regs R.out + 1) (s.regs R.d)
  let t := store t (s.regs R.out + 2) (s.regs R.a)
  let t := store t (s.regs R.out + 3) (s.regs R.b)
  let t := setReg t R.out (s.regs R.out + 4)
  let t := setReg t R.row (s.regs R.row + 1)
  let t := setReg t R.src (s.regs R.src + 4)
  setReg t R.pc (s.regs R.pc + 1)

theorem emit_run (s : St) : Run B.emit s B.record (emit s) := by
  apply Run.store
  apply Run.store
  apply Run.store
  apply Run.store
  apply Run.assign
  apply Run.assign
  apply Run.assign
  apply Run.assign
  exact Run.jump (l := .record) Run.refl

theorem emit_here (s : St) : At (emit s).mem (s.regs R.out) (fields s) := by
  simp [emit, setReg, store, fields, At_cons]

theorem emit_frame {a : Nat} (outside : a < s.regs R.out ∨ s.regs R.out + 4 ≤ a) :
    (emit s).mem a = s.mem a := by
  simp only [emit, setReg, store, upd_apply]
  repeat' first | rfl | split | omega

theorem emit_below {a : Nat} (lt : a < s.regs R.out) : (emit s).mem a = s.mem a :=
  emit_frame (.inl lt)

end FormLang.Stage2.SimdGuest.Record
