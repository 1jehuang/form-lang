import FormLang.Stage2.RegisterGuestExprScalarHead
import FormLang.Stage2.RegisterGuestExpr

/-! First-pass scalar write spans and the concrete statement edges outside
`expression`. No vector reservation occurs on these edges. -/
namespace FormLang.Stage2.RegisterGuest.ScalarExec
open Isa NamedScalar SelfHost SelfHost.Stage1
open NamedControl (Cmd MarkedRow)

variable {s t u : St} {n : Nat} {bs cs : List Basic} {ts : MarkedRow}

/-- Live state across the two separate expression calls of one store.
`target` and `mode` are deliberately not shared between the calls. -/
structure Piece (s t : St) (bs : List Basic) : Prop where
  pc : t.regs R.pc = s.regs R.pc + 4*bs.length
  cursor : t.regs R.cursor = s.regs R.cursor
  count : t.regs R.count = s.regs R.count
  gap : t.regs R.gap = s.regs R.gap
  code : At t.mem (s.regs R.pc) (assemble (bs.map Instr.basic))
  same : ∀ i, (i < 5200 ∨ 5248 ≤ i) → (i < s.regs R.pc ∨ t.regs R.pc ≤ i) → t.mem i = s.mem i

theorem Piece.append (left : Piece s t bs) (right : Piece t u cs) (pc : 10000 ≤ s.regs R.pc) :
    Piece s u (bs ++ cs) := by
  have mid := left.pc
  have last := right.pc
  refine ⟨by rw [List.length_append]; omega, right.cursor.trans left.cursor,
    right.count.trans left.count, right.gap.trans left.gap, ?_, ?_⟩
  · rw [List.map_append,assemble,List.flatMap_append,At_append,← assemble,assemble_length,
      List.length_map,← mid]
    refine ⟨At_frame left.code ?_,right.code⟩
    intro i lo hi
    rw [assemble_length,List.length_map] at hi
    exact right.same i (.inr (by omega)) (.inl (by omega))
  · intro i stack away
    exact (right.same i stack (by omega)).trans (left.same i stack (by omega))

theorem width (l : Line n) : (Cmd.scalar l).width = l.expand.code.length := by
  simp [Cmd.width,Cmd.fixed,Cmd.uses]

theorem emitted (d : Dict) (l : Line n) (out : Piece s t l.expand.code)
    (p : t.regs R.p = s.regs R.p + 3*ts.length) :
    Emitted s t ts (Wire.words d (Wire.cmd (.scalar l))) [] := by
  rw [Wire.words_cmd]
  change Emitted s t ts (assemble (l.expand.code.map Instr.basic) ++ []) []
  rw [List.append_nil]
  exact ⟨p,by rw [assemble_length,List.length_map,out.pc],out.cursor,out.count,out.gap,
    out.code,At_nil _ _,fun i stack away _ => out.same i stack away⟩

def afterEq (s : St) := setReg s R.p (s.regs R.p + 3)

theorem assignment (eq : s.mem (s.regs R.p) = 61) : Run B.assignment s B.expression (afterEq s) :=
  Run.no (decide_eq_false (not_not_intro eq)) (Run.assign (Run.label Run.refl))

def addrStart (s : St) := setReg (setReg s R.mode 1) R.p (s.regs R.p + 3)

theorem store_start (s : St) : Run B.store_address s B.expression (addrStart s) :=
  Run.assign (Run.assign (Run.jump (l := .expression) Run.refl))

private def fromAddress (s : St) := setReg s R.name (s.mem (s.regs R.p + 6))

def rhsStart (s : St) :=
  afterEq (setReg (setReg (afterEq (fromAddress s)) R.target (s.regs R.left)) R.mode 2)

/-- `]` and `=` are tested before looking at the first RHS token. A name
has to be checked separately: vector stores take a different path. -/
private theorem address (close : s.mem (s.regs R.p) = 93) (eq : s.mem (s.regs R.p+3) = 61)
    (rhs : s.mem (s.regs R.p+6) < 2000000 ∨ s.mem (s.mem (s.regs R.p+6)+3) < 33) :
    Run B.address s B.scalar_store (fromAddress s) := by
  refine Run.no (decide_eq_false (not_not_intro close)) ?_
  refine Run.no (decide_eq_false (not_not_intro eq)) (Run.assign ?_)
  by_cases literal : s.mem (s.regs R.p+6) < 2000000
  · exact Run.yes (l := .scalar_store) (decide_eq_true literal) Run.refl
  · refine Run.no (decide_eq_false literal) ?_
    exact Run.no (decide_eq_false (Nat.not_le.mpr (rhs.resolve_left literal))) (Run.label Run.refl)

theorem store_rhs (close : s.mem (s.regs R.p) = 93) (eq : s.mem (s.regs R.p+3) = 61)
    (rhs : s.mem (s.regs R.p+6) < 2000000 ∨ s.mem (s.mem (s.regs R.p+6)+3) < 33) :
    Run B.address s B.expression (rhsStart s) := by
  refine (address close eq rhs).trans ?_
  iterate 3 refine Run.assign ?_
  exact Run.jump (l := .assignment) (assignment eq)

private def done (s : St) :=
  setReg (Pass.put4 s (s.regs R.pc) 4 (s.regs R.target) (s.regs R.left) 0) R.pc (s.regs R.pc + 4)

private theorem write (s : St) : Run B.store s B.next_line (done s) := by
  iterate 4 refine Run.store ?_
  exact Run.assign (Run.jump (l := .next_line) Run.refl)

theorem store_finish {addr val : Nat} (target : s.regs R.target = addr) (left : s.regs R.left = val) :
    ∃ t, Run B.store s B.next_line t ∧ Piece s t [.st addr val] ∧ t.regs R.p = s.regs R.p := by
  rw [← target,← left]
  exact ⟨_,write s,⟨rfl,rfl,rfl,rfl,Pass.put4_at _ _ _ _ _ _,
    fun i _ away => Pass.put4_frame _ _ _ _ _ _ i away⟩,rfl⟩

end FormLang.Stage2.RegisterGuest.ScalarExec
