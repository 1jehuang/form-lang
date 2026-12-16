import FormLang.Stage2.SimdGuestFrame

/-!
# Slot 37: the vector plan read and width checks

The four values are read from the next plan record in memory, not inferred
from the reservation. `Plan.Valid` gives the declaration checks on body
rows. Only the compulsory first row may enter `init_width`.
-/
namespace FormLang.Stage2.SimdGuest.Patch
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost SelfHost.Stage1

variable {s : St} {p : List Row} {raw : List Nat} {i : Nat} {v : Plan}

/-- State at `span`. The first assignment of `width` is superseded on
transfers and on the initialization path. -/
def sized (s : St) (op d a b w : Nat) : St :=
  let t := setReg (setReg (setReg (setReg s R.op op) R.d d) R.a a) R.b b
  setReg (setReg t R.plan (s.regs R.plan + 4)) R.width w

theorem set_twice (s : St) (r : Fin 22) (x y : Nat) :
    setReg (setReg s r x) r y = setReg s r y := by
  refine NamedScalar.State.ext ?_ rfl
  funext k
  by_cases h : k = r <;> simp [setReg, h]

theorem cells_append (p q : List Row) : cells (p ++ q) = cells p ++ cells q := by
  have eq : plans (p ++ q) = plans p ++ plans q := by
    induction p with
    | nil => rfl
    | cons r p ih => cases r <;> simp [plans, ih]
  rw [cells, eq, List.flatMap_append]; rfl

private theorem next_plan (src : p[i]? = some (.vector v)) (frame : Dispatch p raw i s) :
    s.regs R.plan + 4 ≤ s.regs R.image ∧ At s.mem (s.regs R.plan) v.cells := by
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp src
  have split : cells p = cells (p.take i) ++ (v.cells ++ cells (p.drop (i+1))) := by
    conv => lhs; rw [← List.take_append_drop i p, List.drop_eq_getElem_cons hi, eq]
    rw [cells_append]; rfl
  rw [frame.plan, frame.image, imageBase, split]
  have h := frame.plans
  rw [split, At_append, At_append] at h
  refine ⟨?_, h.2.1⟩
  rw [List.length_append, List.length_append, v.cells_length]; omega

private theorem read_plan {op d a b : Nat} (space : s.regs R.plan + 4 ≤ s.regs R.image)
    (data : At s.mem (s.regs R.plan) [op, d, a, b]) :
    Run B.vector s B.vector_width (sized s op d a b 1) := by
  simp only [At_cons] at data
  obtain ⟨ho, hd, ha, hb, _⟩ := data
  rw [← ho, ← hd, ← ha, ← hb]
  refine Run.no (decide_eq_false (Nat.not_lt_of_ge space)) ?_
  apply Run.assign; apply Run.assign; apply Run.assign; apply Run.assign
  apply Run.assign; apply Run.assign; exact Run.refl

theorem ne_false {x y : Nat} (h : x = y) : decide (x ≠ y) = false :=
  decide_eq_false (fun ne => ne h)

private theorem head_width (pc : s.regs R.pc = 0) :
    Run B.vector_width (sized s 16 (s.regs R.n) 0 0 1) B.span
      (sized s 16 (s.regs R.n) 0 0 (10 + s.regs R.n)) := by
  refine Run.yes (l := .init_width) rfl ?_
  refine Run.no (ne_false pc) ?_
  apply Run.no rfl; apply Run.no rfl; apply Run.assign; apply Run.label
  change Run B.span (setReg (sized s 16 (s.regs R.n) 0 0 1) R.width (10 + s.regs R.n)) _ _
  unfold sized
  rw [set_twice]; exact Run.refl

private def bodyWidth (op : Nat) : Nat := if op < 20 ∨ 22 ≤ op then 1 else 8

private theorem body_width {op d a b : Nat} (ok : Guards (s.regs R.n) op d a b) :
    Run B.vector_width (sized s op d a b 1) B.span (sized s op d a b (bodyWidth op)) := by
  obtain ⟨lo, hi, hd, _, args⟩ := ok
  refine Run.no (decide_eq_false (show op ≠ 16 by omega)) ?_
  refine Run.no (decide_eq_false (Nat.not_lt_of_ge lo)) ?_
  refine Run.no (decide_eq_false (Nat.not_lt_of_ge hi)) ?_
  refine Run.no (decide_eq_false (Nat.not_le_of_gt hd)) ?_
  unfold bodyWidth
  by_cases binary : 22 ≤ op
  · rw [ite_eq_left (Or.inr binary)]
    rw [ite_eq_left binary] at args
    refine Run.yes (l := .binary) (decide_eq_true binary) ?_
    refine Run.no (decide_eq_false (Nat.not_le_of_gt args.1)) (Run.label ?_)
    refine Run.no (decide_eq_false (Nat.not_le_of_gt args.2)) ?_
    exact Run.jump (l := .span) Run.refl
  rw [ite_eq_right binary] at args
  refine Run.no (decide_eq_false binary) ?_
  refine Run.no (ne_false args.1) ?_
  by_cases unary : op < 19
  · rw [ite_eq_left (Or.inl (show op < 20 by omega))]
    have ha := (ite_eq_left unary).mp args.2
    refine Run.yes (l := .unary) (decide_eq_true unary) ?_
    refine Run.no (decide_eq_false (Nat.not_le_of_gt ha)) ?_
    exact Run.jump (l := .span) Run.refl
  have ha := (ite_eq_right unary).mp args.2
  refine Run.no (decide_eq_false unary) ?_
  refine Run.no (decide_eq_false (Nat.not_lt_of_ge ha)) ?_
  by_cases splat : op = 19
  · rw [ite_eq_left (Or.inl (show op < 20 by omega))]
    exact Run.yes (l := .span) (decide_eq_true splat) Run.refl
  rw [ite_eq_right (show ¬(op < 20 ∨ 22 ≤ op) by omega)]
  refine Run.no (decide_eq_false splat) ?_
  apply Run.assign; apply Run.jump (l := .span)
  change Run B.span (setReg (sized s op d a b 1) R.width 8) _ _
  unfold sized
  rw [set_twice]; exact Run.refl

private theorem width_eq {n op d a b : Nat} (ok : v.Valid n)
    (eq : v.cells = [op, d, a, b]) : v.width = bodyWidth op := by
  cases v with
  | init => contradiction
  | bin f => cases f <;> cases eq <;> rfl
  | _ => cases eq; rfl

/-- No second initialization, even if a later plan cursor points at a
physical group number equal to the declared count. -/
theorem kind (ok : Valid p) (src : p[i]? = some (.vector v)) (frame : Dispatch p raw i s) :
    (v = .init (s.regs R.n) ∧ s.regs R.pc = 0) ∨ v.Valid (s.regs R.n) := by
  rw [frame.n, frame.pc]
  obtain ⟨n, tail, rfl, _, _, _, body⟩ := ok
  cases i with
  | zero => cases src; exact .inl ⟨rfl, rfl⟩
  | succ i => exact .inr (body (.vector v) (List.mem_iff_getElem?.mpr ⟨i, src⟩))

theorem dispatch (ok : Valid p) (src : p[i]? = some (.vector v)) (frame : Dispatch p raw i s)
    (bound : s.regs R.n ≤ 16) :
    ∃ op d a b, v.cells = [op, d, a, b] ∧ Run B.vector s B.span (sized s op d a b v.width) := by
  obtain ⟨space, data⟩ := next_plan src frame
  rcases kind ok src frame with ⟨rfl, pc⟩ | valid
  · exact ⟨_, _, _, _, rfl, (read_plan space data).trans (head_width pc)⟩
  obtain ⟨op, d, a, b, eq, hit⟩ := decode_cells bound valid
  rw [eq] at data
  rw [width_eq valid eq]
  exact ⟨_, _, _, _, eq, (read_plan space data).trans (body_width (decode_guards.mp
    (Option.isSome_iff_exists.mpr ⟨_, hit⟩)))⟩

end FormLang.Stage2.SimdGuest.Patch
