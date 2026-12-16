import FormLang.Stage2.SimdGuestBounds

/-!
# Slot 37: scalar reservations

The scalar path measures the next expansion in the **native** table and
scans the unread suffix of the ordinary two-pass emitter's payload. It
changes no memory. At `emit`, the only changed row fields are the absolute
old-PC targets of control transfers, not yet compact displacements.
-/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan Backend.Rv64

variable {p : List Row} {raw : List Nat} {i : Nat} {ins : Isa.Instr} {s : St}

namespace Scalar

def width (s : St) :=
  s.mem (s.regs R.table + s.regs R.pc + 1) - s.mem (s.regs R.table + s.regs R.pc)

/-- Every word seen by the scan fits the eventual `copy` guard too. The
terminal ECALL is outside the half-open interval, even on the last row. -/
structure Span (s : St) (ins : Isa.Instr) : Prop where
  measured : width s = rvLen ins
  shape : WidthOK ins (rvLen ins)
  room : s.regs R.rv + rvLen ins ≤ s.regs R.end
  words : ∀ k < rvLen ins, s.mem (s.regs R.rv + k) ≠ 301990003 ∧ s.mem (s.regs R.rv + k) < 2^32

private theorem not_fence (h : Input p raw) (src : p[i]? = some (.scalar ins)) :
    ins ≠ .basic .fence := by
  rintro rfl
  exact h.valid.no_fence (List.mem_iff_getElem?.mpr ⟨_, src⟩)

/-- Rebase the emitter's relocation table onto the fourth input span. The
first `offset p i` payload cells may already have been overwritten. -/
theorem span (h : Input p raw) (src : p[i]? = some (.scalar ins)) (d : Dispatch p raw i s) :
    Span s ins := by
  have table := (h.layout d.entries).1
  have checks := h.scalar.scalar table src (not_fence h src)
  rw [table_scalar table src] at checks
  refine ⟨?_, checks.1, ?_, ?_⟩
  · rw [width, d.table, d.pc, Nat.add_assoc]
    exact table_scalar table src
  · have next := h.offset_le (i+1)
    rw [offset_succ src, Row.words] at next
    rw [d.rv, d.stop, tableBase]; omega
  · intro k hk
    obtain ⟨w, hit, ne⟩ := checks.2 k hk
    have read := at_cell (i := k) (w := w) d.payload (by rw [List.getElem?_drop, hit])
    rw [d.rv, read]
    exact ⟨ne, NativeWordBounds.words_bound h.scalar.normal h.scalar.emitted w
      (List.mem_iff_getElem?.mpr ⟨_, hit⟩)⟩

private def scan (s : St) (w k : Nat) := setReg (setReg s R.width w) R.i k

private theorem increment (s : St) (w k : Nat) :
    setReg (scan s w k) R.i (k+1) = scan s w (k+1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases h : r = R.i <;> simp [scan, setReg, h]

/-- The loop is post-tested. The final state has `i = width` and `rv`
still unadvanced. -/
private theorem words {w k : Nat} (clean : ∀ j < w, s.mem (s.regs R.rv + j) ≠ 301990003)
    (hk : k < w) : Run B.scalar_words (scan s w k) B.scalar_done (scan s w w) := by
  refine .no (decide_eq_false (clean k hk)) (.assign ?_)
  change Run _ (setReg (scan s w k) R.i (k+1)) _ _
  rw [increment]
  by_cases more : k+1 < w
  · exact .yes (decide_eq_true more) (words clean more)
  · refine .no (decide_eq_false more) ?_
    rw [show k+1 = w by omega]; exact .refl
termination_by w - k

private theorem within {x y : Nat} (h : x ≤ y) : decide (x > y) = false :=
  decide_eq_false (Nat.not_lt.mpr h)

private theorem prefix_run (span : Span s ins) (op : s.regs R.op ≤ 7) :
    Run B.scalar s B.scalar_done (scan s (rvLen ins) (rvLen ins)) := by
  refine .no (within op) (.assign ?_)
  change Run _ (setReg s R.width (width s)) _ _
  rw [span.measured]
  refine .no (decide_eq_false (Nat.ne_of_gt span.shape.1)) ?_
  refine .no (within span.shape.2.1) ?_
  refine .no (within span.room) (.assign (.label ?_))
  exact words (s := s) (fun j hj => (span.words j hj).1) span.shape.1

/-! The state at `scalar_done` already has the four fields from `read`.
Re-expressing it with their canonical values lets each fixed opcode and
unused-field test reduce definitionally. -/

private def loaded (s : St) (op d a b : Nat) :=
  setReg (setReg (setReg (setReg s R.op op) R.d d) R.a a) R.b b

private theorem loaded_eq {op d a b : Nat} (eq : fields s = [op, d, a, b]) :
    loaded s op d a b = s := by
  have self (r : Fin 22) : setReg s r (s.regs r) = s := by
    refine NamedScalar.State.ext ?_ rfl
    funext i
    by_cases h : i = r <;> simp [setReg, h]
  simp [fields] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  rw [loaded, self, self, self, self]

private def advance (s : St) := setReg s R.rv (s.regs R.rv + s.regs R.width)

private def stage (s : St) : Isa.Instr → St
  | .basic _ => advance s
  | .bz .. => setReg (advance s) R.b (s.regs R.pc + s.regs R.b)
  | .jmp _ => setReg (advance s) R.a
      (if s.regs R.d = 1 then s.regs R.pc - s.regs R.a else s.regs R.pc + s.regs R.a)

private structure Checked (s : St) (ins : Isa.Instr) : Prop where
  opcode : s.regs R.op ≤ 7
  values : fields (stage s ins) = pendingRow (s.regs R.pc) (.scalar ins)
  run : Run B.scalar_done s B.emit (stage s ins)

private theorem same {x y : Nat} (h : x = y) : decide (x ≠ y) = false :=
  decide_eq_false (fun ne => ne h)

/-- Add and both kinds of control transfer fall through the special-width
cases. The next test, at index seven in `scalar_done`, is `op = 7`. -/
private theorem single {t : St} (d : s.regs R.d ≤ 26) (w : s.regs R.width = 1)
    (op : s.regs R.op = 1 ∨ 6 ≤ s.regs R.op)
    (tail : Run (B.scalar_done.drop 7) (advance s) B.emit t) : Run B.scalar_done s B.emit t := by
  refine .assign (.no (within d) ?_)
  refine .no (decide_eq_false (show s.regs R.op ≠ 0 by omega)) ?_
  refine .no (decide_eq_false (show s.regs R.op ≠ 2 by omega)) ?_
  refine .no (decide_eq_false (show s.regs R.op ≠ 3 by omega)) ?_
  refine .no (decide_eq_false (show s.regs R.op ≠ 4 by omega)) ?_
  exact .no (same w) tail

private theorem arithmetic (a : s.regs R.a ≤ 26) (b : s.regs R.b ≤ 26) :
    Run B.arithmetic s B.emit s := .no (within a) (.no (within b) (.jump .refl))

private theorem memory (w : s.regs R.width = 3) (a : s.regs R.a ≤ 26) (b : s.regs R.b = 0) :
    Run B.memory s B.emit s := .no (same w) (.no (within a) (.no (same b) (.jump .refl)))

private theorem basic {x : Isa.Basic} (args : operands (.basic x) = true) (nf : x ≠ .fence)
    (shape : WidthOK (.basic x) (s.regs R.width)) (vals : fields s = Isa.encode (.basic x)) :
    Checked s (.basic x) := by
  have w := shape.2.2
  cases x with
  | fence => contradiction
  | ldw | stw => cases args
  | li d x =>
    rw [← loaded_eq vals]
    have hd : d ≤ 26 := (of_decide_eq_true args).1
    exact ⟨Nat.zero_le _, rfl, .assign (.no (within hd) (.yes rfl (.no rfl (.jump .refl))))⟩
  | add d a b =>
    rw [← loaded_eq vals]
    obtain ⟨hd, ha, hb⟩ := of_decide_eq_true args
    refine ⟨(by decide : 1 ≤ 7), rfl, single hd w (.inl rfl) ?_⟩
    exact .no rfl (.yes rfl (arithmetic ha hb))
  | sub d a b =>
    rw [← loaded_eq vals]
    obtain ⟨hd, ha, hb⟩ := of_decide_eq_true args
    refine ⟨(by decide : 2 ≤ 7), rfl, .assign (.no (within hd) (.no rfl (.yes rfl ?_)))⟩
    exact .no (same w) (.label (arithmetic ha hb))
  | ld d a =>
    rw [← loaded_eq vals]
    obtain ⟨hd, ha⟩ := of_decide_eq_true args
    refine ⟨(by decide : 3 ≤ 7), rfl, .assign (.no (within hd) (.no rfl (.no rfl ?_)))⟩
    exact .yes rfl (memory w ha rfl)
  | st d a =>
    rw [← loaded_eq vals]
    obtain ⟨hd, ha⟩ := of_decide_eq_true args
    refine ⟨(by decide : 4 ≤ 7), rfl, .assign (.no (within hd) (.no rfl (.no rfl ?_)))⟩
    exact .no rfl (.yes rfl (memory w ha rfl))

private theorem conditional {r : Nat} {off : Int} (args : operands (.bz r off) = true)
    (w : s.regs R.width = 1) (vals : fields s = Isa.encode (.bz r off)) :
    Checked s (.bz r off) := by
  obtain ⟨hd, pos, cap⟩ := (operands_bz _ _).mp args
  have size : off.toNat ≤ 16384 := by omega
  simp only [Isa.encode, Isa.encInt, ite_eq_left pos] at vals
  rw [← loaded_eq vals]
  refine ⟨(by decide : 6 ≤ 7), ?_, single hd w (.inr (Nat.le_refl 6)) ?_⟩
  · simp only [pendingRow, Isa.encInt, ite_eq_left pos]; rfl
  · exact .no rfl (.no rfl (.no rfl (.no (within size) (.assign (.jump .refl)))))

private theorem jump {off : Int} (args : operands (.jmp off) = true)
    (w : s.regs R.width = 1) (vals : fields s = Isa.encode (.jmp off))
    (target : 0 ≤ (s.regs R.pc : Int) + off) : Checked s (.jmp off) := by
  have cap := (operands_jmp _).mp args
  have bounds : (Isa.encInt off).1 ≤ 26 ∧ (Isa.encInt off).2 ≤ 16384 := by
    unfold Isa.encInt; split <;> dsimp only <;> omega
  rw [← loaded_eq vals]
  refine ⟨Nat.le_refl 7, rfl, single bounds.1 w (.inr (by decide : 6 ≤ 7)) ?_⟩
  refine .yes rfl (.no rfl (.no (within bounds.2) ?_))
  by_cases pos : 0 ≤ off
  · simp only [Isa.encInt, ite_eq_left pos]
    exact .no rfl (.no rfl (.assign (.jump .refl)))
  · have back : (-off).toNat ≤ s.regs R.pc := by omega
    simp only [Isa.encInt, ite_eq_right pos]
    exact .yes rfl (.no (within back) (.assign (.jump .refl)))

private theorem checked (h : Input p raw) (src : p[i]? = some (.scalar ins))
    (d : Dispatch p raw i s) (vals : fields s = Isa.encode ins) (span : Span s ins) :
    Checked (scan s (rvLen ins) (rvLen ins)) ins := by
  have args := h.fields ins (List.mem_iff_getElem?.mpr ⟨_, reserve_scalar src⟩)
  cases ins with
  | basic x =>
    exact basic args (fun eq => not_fence h src (congrArg Isa.Instr.basic eq)) span.shape vals
  | bz => exact conditional args span.shape.2.2 vals
  | jmp off =>
    obtain ⟨j, _, _, edge⟩ := h.edges _ _ src
    have target : 0 ≤ (s.regs R.pc : Int) + off := by rw [d.pc, edge]; exact Int.natCast_nonneg _
    exact jump args span.shape.2.2 vals target

private theorem frame (done : Checked (scan s (rvLen ins) (rvLen ins)) ins) :
    let t := stage (scan s (rvLen ins) (rvLen ins)) ins
    Emit (.scalar ins) s t ∧ t.mem = s.mem := by
  cases ins <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, done.values⟩, rfl⟩

end Scalar

/-- Complete `scalar` through `backward`, stopping before the first `emit`
store. No execution or acceptance of a later phase is assumed. -/
theorem scalar : ScalarCut := by
  intro p raw i ins s h src d vals
  have span := Scalar.span h src d
  have done := Scalar.checked h src d vals span
  exact ⟨_, (Scalar.prefix_run span done.opcode).trans done.run, Scalar.frame done⟩

end FormLang.Stage2.SimdGuest
