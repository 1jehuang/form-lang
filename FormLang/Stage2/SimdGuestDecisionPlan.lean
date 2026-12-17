import FormLang.Stage2.SimdGuestDecisionFrame
import FormLang.Stage2.SimdGuestPatchWidth

/-! Read a raw plan record, including its unused fields. Noninitial rows
use the shared vector decoder. A second initialization is illegal even if
its group count agrees. Failed width checks do not touch the payload. -/
namespace FormLang.Stage2.SimdGuest.Decision
open Simd.Relocation Simd.Relocation.VectorPlan

/-- The declaration count is the group count checked by the header.
At later PCs, even a well-formed initialization must be refused. -/
def planCheck (n pc : Nat) (q : Quad) : Option Plan :=
  if q.op = 16 then
    if pc = 0 ∧ q.a = 0 ∧ q.b = 0 then some (.init n) else none
  else decode n q.op q.d q.a q.b

def sized (s : St) (q : Quad) (width : Nat) := Patch.sized s q.op q.d q.a q.b width

private def width (op : Nat) := if 20 ≤ op ∧ op < 22 then 8 else 1

private theorem width_eq {v : Plan} {q : Quad} {n : Nat} (ok : v.Valid n)
    (eq : v.cells = [q.op, q.d, q.a, q.b]) : v.width = width q.op := by
  cases q with
  | mk op d a b =>
    cases v with
    | init => contradiction
    | bin f => cases f <;> cases eq <;> rfl
    | _ => cases eq; rfl

private theorem read (s : St) (space : s.regs R.plan + 4 ≤ s.regs R.image) :
    Run B.vector s B.vector_width (sized s (fetch s.mem (s.regs R.plan)) 1) :=
  .no (decide_eq_false (Nat.not_lt_of_ge space))
    (.assign (.assign (.assign (.assign (.assign (.assign .refl))))))

private theorem body_path (s : St) (q : Quad) (bound : s.regs R.n ≤ 16) (body : q.op ≠ 16) :
    let ok := Guards (s.regs R.n) q.op q.d q.a q.b
    Run B.vector_width (sized s q 1) (if ok then B.span else B.halt)
      (if ok then sized s q (width q.op) else sized s q 1) := by
  dsimp only [Guards]
  refine .no (decide_eq_false body) ?_
  by_cases lo : q.op < 17
  · simp only [Nat.not_le.mpr lo, false_and, ↓reduceIte]
    exact .yes (l := .halt) (decide_eq_true lo) .refl
  refine .no (decide_eq_false lo) ?_
  by_cases hi : q.op > 29
  · simp only [Nat.not_le.mpr hi, false_and, and_false, ↓reduceIte]
    exact .yes (l := .halt) (decide_eq_true hi) .refl
  refine .no (decide_eq_false hi) ?_
  by_cases dest : q.d ≥ s.regs R.n
  · simp only [Nat.not_lt.mpr dest, false_and, and_false, ↓reduceIte]
    exact .yes (l := .halt) (decide_eq_true dest) .refl
  refine .no (decide_eq_false dest) ?_
  simp only [Nat.le_of_not_lt lo, Nat.le_of_not_lt hi, Nat.lt_of_not_le dest, bound, true_and]
  by_cases bin : 22 ≤ q.op
  · refine .yes (l := .binary) (decide_eq_true bin) ?_
    simp only [bin, ↓reduceIte, width, Nat.not_lt.mpr bin, and_false]
    by_cases hb : q.b ≥ s.regs R.n
    · simp only [Nat.not_lt.mpr hb, false_and, ↓reduceIte]
      exact .yes (l := .halt) (decide_eq_true hb) .refl
    refine .no (decide_eq_false hb) (.label ?_)
    simp only [Nat.lt_of_not_le hb, true_and]
    split
    · rename_i ok; exact .no (decide_eq_false (Nat.not_le.mpr ok)) (.jump (l := .span) .refl)
    · rename_i bad; exact .yes (l := .halt) (decide_eq_true (Nat.le_of_not_lt bad)) .refl
  refine .no (decide_eq_false bin) ?_
  by_cases unused : q.b ≠ 0
  · simp only [bin, unused, false_and, ↓reduceIte]
    exact .yes (l := .halt) (decide_eq_true unused) .refl
  refine .no (decide_eq_false unused) ?_
  simp only [bin, show q.b = 0 by omega, true_and, ↓reduceIte]
  by_cases unary : q.op < 19
  · refine .yes (l := .unary) (decide_eq_true unary) ?_
    simp only [unary, width, show ¬20 ≤ q.op by omega, false_and, ↓reduceIte]
    split
    · rename_i ok; exact .no (decide_eq_false (Nat.not_le.mpr ok)) (.jump (l := .span) .refl)
    · rename_i bad; exact .yes (l := .halt) (decide_eq_true (Nat.le_of_not_lt bad)) .refl
  refine .no (decide_eq_false unary) ?_
  simp only [unary, ↓reduceIte]
  split
  · rename_i ha
    refine .no (decide_eq_false (Nat.not_lt.mpr ha)) ?_
    by_cases splat : q.op = 19
    · rw [show width q.op = 1 by rw [splat]; rfl]
      exact .yes (l := .span) (decide_eq_true splat) .refl
    rw [show width q.op = 8 by unfold width; rw [ite_eq_left (by omega)]]
    refine .no (decide_eq_false splat) (.assign (.jump (l := .span) ?_))
    change Run B.span (setReg (sized s q 1) R.width 8) _ _
    unfold sized Patch.sized
    rw [Patch.set_twice]
    exact .refl
  · rename_i bad; exact .yes (l := .halt) (decide_eq_true (Nat.lt_of_not_le bad)) .refl

private theorem init_path (s : St) (q : Quad) (init : q.op = 16) :
    let ok := s.regs R.pc = 0 ∧ q.a = 0 ∧ q.b = 0
    Run B.vector_width (sized s q 1) (if ok then B.span else B.halt)
      (if ok then sized s q (10 + s.regs R.n) else sized s q 1) := by
  dsimp only
  refine .yes (l := .init_width) (decide_eq_true init) ?_
  by_cases pc : s.regs R.pc = 0
  · refine .no (Patch.ne_false pc) ?_
    by_cases ha : q.a = 0
    · refine .no (Patch.ne_false ha) ?_
      simp only [pc, ha, true_and]
      split
      · rename_i hb
        refine .no (Patch.ne_false hb) (.assign (.label ?_))
        change Run B.span (setReg (sized s q 1) R.width (10 + s.regs R.n)) _ _
        unfold sized Patch.sized
        rw [Patch.set_twice]
        exact .refl
      · rename_i hb; exact .yes (l := .halt) (decide_eq_true hb) .refl
    · simp only [ha, false_and, and_false, ↓reduceIte]
      exact .yes (l := .halt) (decide_eq_true ha) .refl
  · simp only [pc, false_and, ↓reduceIte]
    exact .yes (l := .halt) (decide_eq_true pc) .refl

/-- Both the successful width and each early refusal are computed from
the same four plan cells. The postcondition supplies `Patch.patch`'s
local operand facts, not an assumption on an entire parsed image. -/
def SizedPath (s : St) (q : Quad) : Option Plan → Prop
  | none => ∃ t, Run B.vector s B.halt t ∧ t.mem = s.mem
  | some v => Run B.vector s B.span (sized s q v.width) ∧
      v.cells = [q.op, q.d, q.a, q.b] ∧ (v = .init (s.regs R.n) ∨ v.Valid (s.regs R.n))

private theorem plan_path (s : St) (q : Quad) (bound : s.regs R.n ≤ 16)
    (decl : s.regs R.pc = 0 → q.d = s.regs R.n)
    (load : Run B.vector s B.vector_width (sized s q 1)) :
    SizedPath s q (planCheck (s.regs R.n) (s.regs R.pc) q) := by
  unfold planCheck
  split
  · rename_i init
    have path := init_path s q init
    dsimp only at path
    split
    · rename_i ok
      rw [ite_eq_left ok, ite_eq_left ok] at path
      refine ⟨load.trans path, ?_, .inl rfl⟩
      rw [init, decl ok.1, ok.2.1, ok.2.2]; rfl
    · rename_i bad
      rw [ite_eq_right bad, ite_eq_right bad] at path
      exact ⟨_, load.trans path, rfl⟩
  · rename_i body
    have path := body_path s q bound body
    dsimp only at path
    cases hit : decode (s.regs R.n) q.op q.d q.a q.b with
    | none =>
      have bad := mt decode_guards.mpr (by rw [hit]; decide)
      rw [ite_eq_right bad, ite_eq_right bad] at path
      exact ⟨_, load.trans path, rfl⟩
    | some v =>
      have ok := decode_guards.mp (by rw [hit]; rfl)
      obtain ⟨_, valid, eq⟩ := decode_iff.mp hit
      rw [ite_eq_left ok, ite_eq_left ok, ← width_eq valid eq] at path
      exact ⟨load.trans path, eq, .inr valid⟩

theorem sized_path {l : Layout} {u : Walk} {s : St} (h : Live l u) (f : Matches l u s)
    (space : u.plan + 4 ≤ l.image) :
    SizedPath s (fetch u.mem u.plan) (planCheck l.n u.pc (fetch u.mem u.plan)) := by
  rw [← f.groups, ← f.pc]
  apply plan_path
  · rw [f.groups]; exact h.bounds.groups.2
  · intro pc
    obtain ⟨head, n⟩ := h.initial (f.pc.symm.trans pc)
    rw [f.groups, head]; exact n
  · rw [← f.mem, ← f.plan]
    exact read s (by rw [f.plan, f.image]; exact space)

end FormLang.Stage2.SimdGuest.Decision
