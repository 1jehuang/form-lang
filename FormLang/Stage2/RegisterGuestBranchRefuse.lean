import FormLang.Stage2.RegisterGuestBranch
import FormLang.Stage2.RegisterGuestDispatch
import FormLang.Stage2.RegisterGuestExpr
import FormLang.Stage2.RegisterGuestExprRefuse

/-!
# Refused comparisons in the running register assembler

A failed atom stops inside its operand. Otherwise the first subtraction
can be written even when the second scratch register is unavailable.
If all register checks pass, the branch and jump are written in full and
only the following `next_line` notices an overlong statement. None of
these paths publishes a result. No rollback of earlier rows is assumed.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Cmd Test Cmp Form MarkedRow erase branch_width)
open NamedParse (Names Bytes gotoKey expression)
open NamedScalar (Expr)
open Branch

variable {d : Dict} {ns vs : Names} {ts xs us : MarkedRow} {s t : St}
  {a : Test ns.length} {x : Bytes}

namespace BranchRefusal

private def Refused (start : Cursor) (s : St) : Prop :=
  ∃ t, Run start s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287

private theorem before {p q : Cursor} (path : Run p s q t)
    (same : ∀ i, 75672 ≤ i → t.mem i = s.mem i) (stop : Refused q t) : Refused p s := by
  obtain ⟨_,run,split,total⟩ := stop
  exact ⟨_,path.trans run,split.trans (same _ (by decide)),total.trans (same _ (by decide))⟩

/-- The first subtraction precedes the second scratch check. Equality
and inequality take different edges into the same failing guard. -/
private theorem second_scratch (key : s.mem (s.regs R.p) = s.mem 1500006)
    (space : s.mem (s.regs R.p + 1) ≠ 0) (small : s.regs R.tmp < 27)
    (pair : s.regs R.cmp = 133 ∨ s.regs R.cmp = 161) (over : 26 ≤ s.regs R.tmp)
    (bound : s.regs R.pc < 75672) : Refused B.test s := by
  let u := Pass.put4 s (s.regs R.pc) 2 (s.regs R.tmp) (s.regs R.target) (s.regs R.left)
  let t := setReg u R.pc (s.regs R.pc + 4)
  have halt : Run B.equality t B.halt t := Run.yes (l := .halt) (decide_eq_true over) Run.refl
  have path : Run B.test s B.halt t := by
    refine Run.no (decide_eq_false (not_not_intro key)) (Run.no (decide_eq_false space) ?_)
    refine Run.no (decide_eq_false (Nat.not_le.mpr small)) ?_
    refine Run.no (decide_eq_false (show s.regs R.cmp ≠ 60 by omega)) ?_
    refine Run.yes (l := .subtract) (decide_eq_true (show s.regs R.cmp ≠ 162 by omega)) ?_
    iterate 4 refine Run.store ?_
    refine Run.assign ?_
    rcases pair with ne | eq
    · exact Run.yes (l := .equality) (decide_eq_true ne) halt
    · refine Run.no (decide_eq_false (show s.regs R.cmp ≠ 133 by omega)) ?_
      exact Run.no (decide_eq_false (not_not_intro eq)) (Run.label halt)
  have keep (i : Nat) (hi : 524285 ≤ i) : t.mem i = s.mem i :=
    Pass.put4_frame _ _ _ _ _ _ i (.inr (by omega))
  exact ⟨t,path,keep _ (by decide),keep _ (by decide)⟩

/-- Up to six rows after the right operand, including the symbolic jump.
There is no capacity guard between `test` and the LF. -/
private theorem tail_over (c : Cmp) (tag : s.regs R.cmp = c.tag)
    (tape : Tape d s.mem (s.regs R.p) (ending x ++ [lf])) (name : 2000000 ≤ d x)
    (key : s.mem (s.regs R.p) = s.mem 1500006) (space : s.mem (s.regs R.p + 1) ≠ 0)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (bound : s.regs R.pc < 75672)
    (small : s.regs R.tmp < 27) (pair : c.both = true → s.regs R.tmp < 26)
    (over : 75536 ≤ s.regs R.pc + 4*c.rows) : Refused B.test s := by
  obtain ⟨t,run,out⟩ := test_run c tag key space small pair pc
  have width : t.regs R.pc + 4 = s.regs R.pc + 4*c.rows := by
    rw [out.pc,List.length_append,Isa.assemble_length,Isa.assemble_length,List.length_map]
    cases c <;> rfl
  have size : c.rows ≤ 6 := by cases c <;> decide
  have rest : Tape d t.mem (t.regs R.p) (ending x ++ [lf]) := by
    rw [out.p]
    exact tape.frame fun i hi _ => unchanged out i (.inr (by omega)) (.inr (by omega))
  obtain ⟨u,jump,rows⟩ := jump_run true rest.2.1 name
  have last : u.regs R.pc = t.regs R.pc + 4 := rows.pc
  have line : u.mem (u.regs R.p) = 10 := by
    have pos : u.regs R.p = t.regs R.p + 6 := rows.p
    have p : t.regs R.p = s.regs R.p := out.p
    rw [pos,unchanged rows _ (.inr (by omega)) (.inr (by omega))]
    exact rest.2.2.1.code
  have all := Branch.append out rows pc
  have keep (i : Nat) (hi : 524285 ≤ i) : u.mem i = s.mem i :=
    unchanged all i (.inr (by omega)) (.inr (by omega))
  exact ⟨_,(run.trans jump).trans (Dispatch.full line (by omega)),keep _ (by decide),keep _ (by decide)⟩

private structure Input (d : Dict) (ns vs : Names) (s : St) (ts : MarkedRow) : Prop where
  sym : Symbols d ns vs s.mem
  keys : Keys d s.mem
  tape : Tape d s.mem (s.regs R.p) ts
  lo : 1500000 ≤ s.regs R.p
  pc : 10000 ≤ s.regs R.pc

private theorem test (env : Input d ns vs s (ending x ++ [lf]))
    (tag : s.regs R.cmp = a.cmp.tag) (tmp : s.regs R.tmp = a.tmp)
    (bound : s.regs R.pc < 75672) (left : a.left.ok = true) (right : a.right.ok = true)
    (bad : ¬(s.regs R.pc + 4*a.cmp.rows < 75536 ∧ a.ok = true)) : Refused B.test s := by
  have key := env.tape.1.name.1.trans env.keys.gotoKey.symm
  have space : s.mem (s.regs R.p + 1) ≠ 0 := by rw [env.tape.1.gap]; exact Nat.one_ne_zero
  by_cases small : s.regs R.tmp < 27
  · by_cases pair : a.cmp.both = true → s.regs R.tmp < 26
    · have ok : a.ok = true := by
        simp only [Test.ok,Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨⟨⟨left,right⟩,tmp ▸ small⟩,?_⟩
        cases h : a.cmp.both
        · rfl
        · simpa only [Bool.not_true,Bool.false_or,decide_eq_true_eq] using
            (show a.tmp < 26 from tmp ▸ pair h)
      exact tail_over a.cmp tag env.tape (env.sym.bounds _ env.tape.2.1.name.2).1
        key space env.lo env.pc bound small pair (Nat.le_of_not_lt fun fit => bad ⟨fit,ok⟩)
    · have both : a.cmp.both = true := Decidable.byContradiction fun no =>
        pair fun eq => False.elim (no eq)
      have code : s.regs R.cmp = 133 ∨ s.regs R.cmp = 161 := by
        rw [tag]; simpa only [Cmp.both,Bool.or_eq_true,beq_iff_eq] using both
      exact second_scratch key space small code (Nat.le_of_not_lt fun fit => pair fun _ => fit) bound
  · refine ⟨s,?_,rfl,rfl⟩
    refine Run.no (decide_eq_false (not_not_intro key)) (Run.no (decide_eq_false space) ?_)
    exact Run.yes (l := .halt) (decide_eq_true (Nat.le_of_not_lt small)) Run.refl

/-- A successful operand only needs space at its last atom. Its bounded
unguarded suffix preserves the unconsumed tape, symbols and both status cells. -/
private theorem operand (env : Input d ns vs s (xs ++ us)) (e : Expr ns.length true)
    (base mode : Nat) (spell : erase xs = expression ns e) (tmp : s.regs R.tmp = base)
    (which : s.regs R.mode = mode) (range : 1 ≤ mode ∧ mode ≤ 6)
    (stop : s.mem (s.regs R.p + 3*xs.length) ≠ 43 ∧ s.mem (s.regs R.p + 3*xs.length) ≠ 45)
    (next : ∀ t, Input d ns vs t us → (e.expand base base 0).ok = true →
      t.regs R.pc = s.regs R.pc + 4*e.cost.get .instr → t.regs R.pc < 75672 →
      t.regs R.tmp = (e.expand base base 0).next → t.regs R.cmp = s.regs R.cmp →
      Refused (exprExit mode) t) : Refused B.expression s := by
  obtain ⟨input,tail⟩ := Tape.append_iff.mp env.tape
  by_cases good : s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand base base 0).ok = true
  · obtain ⟨t,run,out,_,live⟩ := expr_operand_last e base mode env.sym input spell env.lo env.pc
      good.1 tmp which range stop good.2
    have cap : t.regs R.pc < 75672 := by rw [out.pc]; exact expr_end_bound good.1 good.2
    have keep (i : Nat) (hi : 75672 ≤ i) : t.mem i = s.mem i :=
      out.same i (.inr (by omega)) (.inr (by omega))
    have lo := env.lo
    have pc := env.pc
    refine before run keep (next t ?_ good.2 ?_ cap live out.cmp)
    · refine ⟨env.sym.frame fun i h _ => keep i (by omega),
        env.keys.transport (.refl _) fun i h _ => keep i (by omega),?_,?_,?_⟩
      · rw [out.p]; exact tail.frame fun i h _ => keep i (by omega)
      · rw [out.p]; omega
      · rw [out.pc]; omega
    · rw [out.pc,expr_rows]
  · obtain ⟨_,run,out⟩ := expr_refuse e base base env.sym input spell env.lo env.pc tmp good
    exact ⟨_,run,out.split,out.total⟩

private theorem comparison_refuse {g : Bool} (env : Input d ns vs s
    (a.cmp.spelling g ++ (xs ++ (ending x ++ [lf])))) (spell : erase xs = expression ns a.rhs)
    (tmp : s.regs R.tmp = a.left.next) (left : a.left.ok = true)
    (bad : ¬(s.regs R.pc + 4*a.rhs.cost.get .instr + 4*a.cmp.rows < 75536 ∧ a.ok = true)) :
    Refused B.comparison s := by
  obtain ⟨cmp,rest⟩ := Tape.append_iff.mp env.tape
  obtain ⟨rhs,tail⟩ := Tape.append_iff.mp rest
  obtain ⟨q,run,head,mem,_,tag,base,mode⟩ := comparison cmp (expr_head env.sym rhs spell).2
  have pc : q.regs R.pc = s.regs R.pc := head.pc
  have here : Input d ns vs q (xs ++ (ending x ++ [lf])) := by
    refine ⟨mem.symm ▸ env.sym,mem.symm ▸ env.keys,?_,?_,pc.symm ▸ env.pc⟩
    · rw [mem,head.p]; exact rest
    · rw [head.p]; exact Nat.le_trans env.lo (Nat.le_add_right _ _)
  have stop : q.mem (q.regs R.p + 3*xs.length) ≠ 43 ∧ q.mem (q.regs R.p + 3*xs.length) ≠ 45 := by
    have high := (env.sym.bounds gotoKey tail.1.name.2).1
    rw [mem,head.p,tail.1.name.1]; omega
  refine before run (fun i _ => congrFun mem i) (operand here a.rhs a.left.next 4 spell
    (base.trans tmp) mode (by decide) stop ?_)
  intro t input right pos cap live code
  apply test input (code.trans tag) live cap left right
  rw [pos,pc]; exact bad

end BranchRefusal

open BranchRefusal in
/-- The complement of the accepted `Branch.condition` resource tests,
with both operand executions discharged by the guest itself. -/
theorem branch_refuse (sym : Symbols d ns vs s.mem) (keys : Keys d s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (form : Form ns ts (.branch a x))
    (base : s.regs R.tmp = ns.length) (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (bad : ¬(s.regs R.pc + 4*(Cmd.branch a x).width < 75536 ∧ a.ok = true)) :
    ∃ t, Run B.condition s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 := by
  obtain ⟨xs,ys,g,rfl,space,left,right⟩ := spelling form
  simp only [List.cons_append,List.append_assoc] at tape
  let q := setReg (setReg s R.mode 3) R.p (s.regs R.p + 3)
  have env : Input d ns vs q (xs ++ (a.cmp.spelling g ++ (ys ++ (ending x ++ [lf])))) :=
    ⟨sym,keys,tape.2,Nat.le_trans lo (Nat.le_add_right _ _),pc⟩
  obtain ⟨input,rest⟩ := Tape.append_iff.mp env.tape
  have start : Run B.condition s B.expression q := by
    refine Run.assign (Run.assign (Run.no (decide_eq_false (first_gap input space)) ?_))
    exact Run.jump (l := .expression) Run.refl
  refine before start (fun _ _ => rfl) (operand env a.lhs ns.length 3 left base rfl (by decide)
    (cmp_stop (Tape.append_iff.mp rest).1) ?_)
  intro t here ok pos _ tmp _
  apply comparison_refuse here right tmp ok
  change t.regs R.pc = s.regs R.pc + 4*a.lhs.cost.get .instr at pos
  rw [branch_width,Nat.mul_add,Nat.mul_add,← Nat.add_assoc,← Nat.add_assoc,← pos] at bad
  exact bad

end FormLang.Stage2.RegisterGuest
