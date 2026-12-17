import FormLang.Stage2.SimdGuestDecisionValidate
import FormLang.Stage2.SimdGuestPatchBody

/-! Vector dispatch on the raw checked prefix. Only the reservation's
interior markers and native words change. Successful patches use the
existing `Plan.patch` and the concrete source path `Patch.patch`. -/
namespace FormLang.Stage2.SimdGuest.Decision
open Simd.Relocation

def vectorPart (u : Walk) (q : Quad) (v : Plan) : Piece :=
  ⟨Patch.put (eraseInterior u.mem u.pc (v.width-1)) u.rv v.patch, v.width-1, v.width, 4, q⟩

def vectorCheck (l : Layout) (u : Walk) : Except Failure Piece :=
  if u.plan + 4 > l.image then .error .missingPlan else
  let q := fetch u.mem u.plan
  match planCheck l.n u.pc q with
  | none => .error .badPlan
  | some v =>
    if u.rv + v.width > l.stop then .error .span else
    if Reserved l u v.width then .ok (vectorPart u q v) else .error .reservation

namespace Vector
variable {l : Layout} {u : Walk} {s : St} {q : Quad} {v : Plan}

private theorem last_row (ok : Reserved l u v.width) :
    u.src + 4 * (v.width - 1) + 4 ≤ l.body :=
  (ok (v.width-1) (by have := v.width_pos; omega)).1

private theorem tables (h : Live l u) (f : Matches l u s) (ok : Reserved l u v.width) :
    Tables (Patch.checked (sized s q v.width)).mem := by
  have := h.remaining
  have := last_row ok
  apply h.tables.frame
  intro a lo _
  rw [Patch.checked_same, show (sized s q v.width).mem = u.mem from f.mem]
  right
  change 8900000 + s.regs R.pc + v.width ≤ a
  rw [f.pc]
  omega

private def advanced (s : St) (v : Plan) : St :=
  setReg (Patch.written s v) R.rv (s.regs R.rv + v.width)

private theorem advance (s : St) (w : s.regs R.width = v.width) :
    Run B.advance (Patch.written s v) B.emit (advanced s v) := by
  refine .assign (.label ?_)
  change Run B.emit (setReg (Patch.written s v) R.rv
    ((Patch.written s v).regs R.rv + (Patch.written s v).regs R.width)) _ _
  simp (disch := decide) only [Patch.written_reg, w]
  exact .refl

private theorem keep (s : St) (v : Plan) (r : Fin 22) (hr : r ≠ R.rv) (hi : r ≠ R.i)
    (hv : r ≠ R.val) (ha : r ≠ R.addr) : (advanced s v).regs r = s.regs r := by
  simp only [advanced, setReg, ite_eq_right hr, Patch.written_reg s v r hi hv ha]

private theorem memory (f : Matches l u s) :
    (advanced (Patch.checked (sized s q v.width)) v).mem = (vectorPart u q v).mem := by
  change Patch.put (eraseInterior s.mem (s.regs R.pc) (v.width-1)) (s.regs R.rv) v.patch = _
  rw [f.mem, f.pc, f.rv]
  rfl

private theorem prepared (h : Live l u) (f : Matches l u s) (room : u.rv + v.width ≤ l.stop)
    (ok : Reserved l u v.width) (q : Quad) :
    Prepared l u (vectorPart u q v) (advanced (Patch.checked (sized s q v.width)) v) := by
  let t := Patch.checked (sized s q v.width)
  have mem := memory (q := q) (v := v) f
  have keepTable : Tables (vectorPart u q v).mem := by
    rw [← mem]
    apply (tables (q := q) h f ok).frame
    intro a lo _
    apply Patch.written_same (s := t) (v := v)
    right
    change s.regs R.rv + v.width ≤ a
    rw [f.rv]
    have := h.bounds.high
    omega
  have clear : Clear (vectorPart u q v).mem := by
    rw [← mem]
    apply h.status.frame
    intro a ha
    have below : a < t.regs R.rv := by
      change a < s.regs R.rv
      rw [f.rv]
      have := h.body
      have := h.bounds.low
      have := h.bounds.start
      omega
    exact (Patch.written_same (s := t) (v := v) (.inl below)).trans
      ((Patch.checked_same (sized s q v.width) (.inl (by omega))).trans (congrFun f.mem a))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, mem, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩,
    last_row ok, keepTable, clear⟩
  all_goals simp (disch := decide) only [keep, vectorPart] <;> try rfl
  · exact f.image
  · exact f.body
  · exact f.stop
  · exact f.table
  · exact f.groups
  · exact congrArg (· + 4) f.plan
  · exact congrArg (· + 4*(v.width-1)) f.src
  · exact congrArg (· + (v.width-1)) f.pc
  · exact congrArg (· + v.width) f.rv
  · exact f.row
  · exact f.out

private theorem patch_path (h : Live l u) (f : Matches l u s)
    (room : u.rv + v.width ≤ l.stop) (ok : Reserved l u v.width)
    (fields : v.cells = [q.op, q.d, q.a, q.b])
    (kind : v = .init (s.regs R.n) ∨ v.Valid (s.regs R.n)) :
    PiecePath B.patch (Patch.checked (sized s q v.width)) l u (.ok (vectorPart u q v)) := by
  let t := Patch.checked (sized s q v.width)
  have groups : 0 < s.regs R.n ∧ s.regs R.n ≤ 16 := by rw [f.groups]; exact h.bounds.groups
  have space : s.regs R.rv + v.width ≤ 8950000 := by
    rw [f.rv]; have := h.bounds.high; omega
  have path := Patch.patch (s := t) (v := v) (tables h f ok) fields.symm kind groups space
  exact ⟨_, path.trans (advance t rfl), prepared h f room ok q⟩

private theorem span_path (h : Live l u) (f : Matches l u s)
    (fields : v.cells = [q.op, q.d, q.a, q.b])
    (kind : v = .init (s.regs R.n) ∨ v.Valid (s.regs R.n)) :
    PiecePath B.span (sized s q v.width) l u
      (if u.rv + v.width > l.stop then .error .span else
       if Reserved l u v.width then .ok (vectorPart u q v) else .error .reservation) := by
  split
  · rename_i bad
    have over : s.regs R.rv + v.width > s.regs R.end := by rw [f.rv, f.stop]; exact bad
    exact ⟨_, .yes (l := .halt) (decide_eq_true over) .refl, show Clear s.mem by rw [f.mem]; exact h.status⟩
  rename_i fits
  have room := Nat.le_of_not_lt fits
  have path := Validate.reservation_path h f q v.width_pos room
  dsimp only at path
  split
  · rename_i ok
    rw [ite_eq_left ok] at path
    exact PiecePath.pre path (patch_path h f room ok fields kind)
  · rename_i bad
    rw [ite_eq_right bad] at path
    exact path

end Vector

/-- This branch is selected solely by the scalar ISA's tag 5. Failure
includes absent plans, bad grouping or fields, payload overflow and an
incorrect ISA, table or payload word anywhere inside the reservation. -/
theorem vector_path {l : Layout} {u : Walk} {s : St} (h : Live l u) (f : Matches l u s) :
    PiecePath B.vector s l u (vectorCheck l u) := by
  unfold vectorCheck
  split
  · rename_i short
    have over : s.regs R.plan + 4 > s.regs R.image := by rw [f.plan, f.image]; exact short
    exact ⟨_, .yes (l := .halt) (decide_eq_true over) .refl, show Clear s.mem by rw [f.mem]; exact h.status⟩
  rename_i room
  have path := sized_path h f (Nat.le_of_not_lt room)
  dsimp only
  cases hit : planCheck l.n u.pc (fetch u.mem u.plan) with
  | none =>
    rw [hit] at path
    obtain ⟨t, run, eq⟩ := path
    exact ⟨t, run, show Clear t.mem by rw [eq, f.mem]; exact h.status⟩
  | some v =>
    rw [hit] at path
    obtain ⟨run, fields, kind⟩ := path
    exact PiecePath.pre run (Vector.span_path h f fields kind)

end FormLang.Stage2.SimdGuest.Decision
