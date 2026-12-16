import FormLang.Stage2.SimdGuestPatchBody
import FormLang.Stage2.SimdGuestPatchValidate

/-!
# Slot 37: a vector record, from the plan read to the common emit path

This is a path in `B.entry` under the resolved named scalar semantics.
It starts with an admitted scalar reservation and the current `Dispatch`
frame. No successful guest result, prepatched body or marker contents are
assumed. Execution of the resulting RVV instructions is a separate claim.
-/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan

namespace Patch

private def advanced (s : St) (v : Plan) : St :=
  setReg (written s v) R.rv (s.regs R.rv + v.width)

private theorem advance (s : St) (v : Plan) (width : s.regs R.width = v.width) :
    Run B.advance (written s v) B.emit (advanced s v) := by
  apply Run.assign; apply Run.label
  change Run B.emit (setReg (written s v) R.rv
    ((written s v).regs R.rv + (written s v).regs R.width)) _ _
  simp (disch := decide) only [written_reg, width]
  exact Run.refl

private theorem advanced_reg (s : St) (v : Plan) (r : Fin 22) (hr : r ≠ R.rv)
    (hi : r ≠ R.i) (hv : r ≠ R.val) (ha : r ≠ R.addr) :
    (advanced s v).regs r = s.regs r := by
  simp only [advanced, setReg, ite_eq_right hr, written_reg s v r hi hv ha]

private theorem emitted (s : St) (v : Plan) {op d a b : Nat} (eq : v.cells = [op, d, a, b]) :
    Emit (.vector v) s (advanced (checked (sized s op d a b v.width)) v) := by
  have len : (cells [.vector v]).length = 4 := by
    change (v.cells ++ []).length = 4
    simp
  constructor
  all_goals simp (disch := decide) only [fields, advanced_reg, Row.old, List.length_replicate,
    Row.words, Plan.patch_length, len]
  all_goals first | rfl | exact eq.symm

private theorem replaced (s : St) (v : Plan) (op d a b : Nat)
    (room : s.regs R.rv + v.width < 8900000) :
    Replaced v s (advanced (checked (sized s op d a b v.width)) v) := by
  let start := sized s op d a b v.width
  refine ⟨written_at (checked start) v, ?_, ?_⟩
  · intro k lo hi
    have high : (checked start).regs R.rv + v.width ≤ 8900000 + (s.regs R.pc + k) := by
      change s.regs R.rv + v.width ≤ _
      omega
    exact (written_same (.inr high)).trans (checked_zero start lo hi)
  · intro x data markers
    exact (written_same (s := checked start) (v := v) data).trans (checked_same start markers)

end Patch

/-- Execute the vector subpath, including all interior checks and the
`advance` instruction. The final source and PC increments belong to `emit`. -/
theorem vector : VectorCut := by
  intro p raw i v s ok src frame
  have n : 0 < s.regs R.n ∧ s.regs R.n ≤ 16 := by rw [frame.n]; exact ok.groups_ok
  obtain ⟨op, d, a, b, eq, read⟩ := Patch.dispatch ok.valid src frame n.2
  let start := Patch.sized s op d a b v.width
  have checked := Patch.validate ok src frame op d a b
  have room := (Patch.span_room ok src frame).2
  have kind := (Patch.kind ok.valid src frame).imp And.left id
  have stores := Patch.patch (v := v) (Patch.checked_tables ok src frame op d a b) eq.symm kind n
    (show s.regs R.rv + v.width ≤ 8950000 by omega)
  have advance := Patch.advance (Patch.checked start) v rfl
  exact ⟨_, read.trans (checked.trans (stores.trans advance)), Patch.emitted s v eq,
    Patch.replaced s v op d a b room⟩

end FormLang.Stage2.SimdGuest
