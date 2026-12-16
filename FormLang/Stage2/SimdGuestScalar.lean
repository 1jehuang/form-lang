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

/-- The loop is post-tested. Induct on the number of words *after* the
current load. The final state has `i = width` and `rv` still unadvanced. -/
private theorem words {w k : Nat} (clean : ∀ j < w, s.mem (s.regs R.rv + j) ≠ 301990003)
    (hk : k < w) : Run B.scalar_words (scan s w k) B.scalar_done (scan s w w) := by
  generalize e : w - (k+1) = n
  induction n generalizing k with
  | zero =>
    refine .no (decide_eq_false (clean k hk)) (.assign ?_)
    change Run _ (setReg (scan s w k) R.i (k+1)) _ _
    rw [increment, show k+1 = w by omega]
    exact .no (decide_eq_false (Nat.lt_irrefl w)) .refl
  | succ n ih =>
    have more : k+1 < w := by omega
    refine .no (decide_eq_false (clean k hk)) (.assign ?_)
    change Run _ (setReg (scan s w k) R.i (k+1)) _ _
    rw [increment]
    exact .yes (decide_eq_true more) (ih more (by omega))

private theorem prefix_run (span : Span s ins) (op : s.regs R.op ≤ 7) :
    Run B.scalar s B.scalar_done (scan s (rvLen ins) (rvLen ins)) := by
  refine .no (decide_eq_false (Nat.not_lt.mpr op)) (.assign ?_)
  change Run _ (setReg s R.width (width s)) _ _
  rw [span.measured]
  refine .no (decide_eq_false (Nat.ne_of_gt span.shape.1)) ?_
  refine .no (decide_eq_false (Nat.not_lt.mpr span.shape.2.1)) ?_
  refine .no (decide_eq_false (Nat.not_lt.mpr span.room)) (.assign (.label ?_))
  exact words (s := s) (fun j hj => (span.words j hj).1) span.shape.1

end Scalar
end FormLang.Stage2.SimdGuest
