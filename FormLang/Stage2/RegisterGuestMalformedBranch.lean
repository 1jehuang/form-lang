import FormLang.Stage2.RegisterGuestMalformedBranchCompare
import FormLang.Stage2.RegisterGuestMalformedBranchJump
import FormLang.Stage2.RegisterGuestMalformedExpr
import FormLang.Stage2.RegisterGuestExpr

/-!
# Malformed conditionals in the running register assembler

From the physical dispatch cut, the only way past the syntax guards is a
pair of spelled expressions, a decoded comparison, and the exact two-token
`goto` suffix. Resources can fail before a syntax error is seen. We follow
those paths too, without requiring that already emitted rows be rolled back.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Cmp Form MarkedRow gap erase)
open NamedParse (Names Token ifKey expression)
open NamedScalar (Expr)

variable {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow}

namespace MalformedBranch

/-- Even on a malformed line the first subtraction precedes the second
scratch check. Its stores do not touch either publication word. -/
private theorem scratch (key : s.mem (s.regs R.p) = s.mem 1500006)
    (space : s.mem (s.regs R.p + 1) ≠ 0) (small : s.regs R.tmp < 27)
    (pair : s.regs R.cmp = 133 ∨ s.regs R.cmp = 161) (full : 26 ≤ s.regs R.tmp)
    (bound : s.regs R.pc < 75672) : Stops B.test s := by
  have sub : Run B.test s B.subtract s := by
    refine Run.no (decide_eq_false (not_not_intro key)) (Run.no (decide_eq_false space) ?_)
    refine Run.no (decide_eq_false (Nat.not_le.mpr small)) ?_
    refine Run.no (decide_eq_false (show s.regs R.cmp ≠ 60 by omega)) ?_
    exact Run.yes (l := .subtract) (decide_eq_true (show s.regs R.cmp ≠ 162 by omega)) Run.refl
  let row := Pass.put4 s (s.regs R.pc) 2 (s.regs R.tmp) (s.regs R.target) (s.regs R.left)
  let t := setReg row R.pc (s.regs R.pc + 4)
  have eq : Run B.subtract s B.equality t := by
    iterate 4 refine Run.store ?_
    refine Run.assign ?_
    rcases pair with ne | eq
    · exact Run.yes (l := .equality) (decide_eq_true ne) Run.refl
    · refine Run.no (decide_eq_false (show s.regs R.cmp ≠ 133 by omega)) ?_
      exact Run.no (decide_eq_false (not_not_intro eq)) (Run.label Run.refl)
  exact Stops.before (sub.trans eq) (fun i hi => Pass.put4_frame _ _ _ _ _ _ i (.inr (by omega)))
    ⟨t,Run.yes (l := .halt) (decide_eq_true full) Run.refl,rfl,rfl⟩

private theorem test_malformed (h : Input d ns vs s ts) (c : Cmp) (tag : s.regs R.cmp = c.tag)
    (bound : s.regs R.pc < 75672) (bad : ¬ ∃ x, ts = Branch.ending x) : Stops B.test s := by
  by_cases key : s.mem (s.regs R.p) = s.mem 1500006
  case neg => exact ⟨s,Run.yes (l := .halt) (decide_eq_true key) Run.refl,rfl,rfl⟩
  by_cases tight : s.mem (s.regs R.p + 1) = 0
  · exact ⟨s,Run.no (decide_eq_false (not_not_intro key))
      (Run.yes (l := .halt) (decide_eq_true tight) Run.refl),rfl,rfl⟩
  by_cases full : 27 ≤ s.regs R.tmp
  · exact ⟨s,Run.no (decide_eq_false (not_not_intro key)) (Run.no (decide_eq_false tight)
      (Run.yes (l := .halt) (decide_eq_true full) Run.refl)),rfl,rfl⟩
  have small := Nat.lt_of_not_ge full
  by_cases two : c.both = true ∧ 26 ≤ s.regs R.tmp
  · have pair : s.regs R.cmp = 133 ∨ s.regs R.cmp = 161 := by
      rw [tag]; simpa only [Cmp.both,Bool.or_eq_true,beq_iff_eq] using two.1
    exact scratch key tight small pair two.2 bound
  have room (both : c.both = true) : s.regs R.tmp < 26 := Nat.lt_of_not_ge fun ge => two ⟨both,ge⟩
  obtain ⟨g,us,rfl⟩ := keyword h.sym h.keys.gotoKey_ne h.tape (key.trans h.keys.gotoKey)
  have separated : g = true := by
    rw [← Bool.not_eq_false]
    exact fun e => tight (by rw [h.tape.1.gap,e]; rfl)
  subst g
  obtain ⟨t,run,out⟩ := Branch.test_run c tag key tight small room h.pc
  have width : t.regs R.pc + 4 = s.regs R.pc + 4*c.rows := by
    rw [out.pc,List.length_append,Isa.assemble_length,Isa.assemble_length,List.length_map]
    cases c <;> rfl
  have size : c.rows ≤ 6 := by cases c <;> decide
  have keep (i : Nat) (hi : 524285 ≤ i) : t.mem i = s.mem i :=
    Branch.unchanged out i (.inr (by omega)) (.inr (by omega))
  have pc : 10000 ≤ t.regs R.pc := by rw [out.pc]; exact Nat.le_trans h.pc (Nat.le_add_right _ _)
  have tail := h.skip (xs := []) rfl out.p pc (fun i hi => keep i (by omega))
  refine Stops.before run keep (jump_tail_malformed tail.sym tail.tape
    (List.forall_mem_cons.mp tail.clean).2 tail.lo (by omega) ?_)
  rintro ⟨x,rfl⟩
  exact bad ⟨x,rfl⟩

/-- Both modes use the live temporary as base. A recognized prefix is
not a guarantee of success: execute its last-atom guard or its refusal. -/
private theorem operand (h : Input d ns vs s ts) (m : Nat)
    (mode : s.regs R.mode = m) (range : 1 ≤ m ∧ m ≤ 6)
    (next : ∀ (xs ys : MarkedRow) (e : Expr ns.length true) (t : St), ts = xs ++ ys →
      erase xs = expression ns e → Input d ns vs t ys → t.regs R.cmp = s.regs R.cmp →
      t.regs R.pc < 75672 → Stops (exprExit m) t) : Stops B.expression s := by
  obtain ⟨xs,ys,e,split,spell,stop⟩ | halt := expr_prefix_or_halt h.sym h.tape h.lo h.pc
  · have input := h.tape
    rw [split,List.append_assoc] at input
    have tape := (Tape.append_iff.mp input).1
    let k := s.regs R.tmp
    by_cases good : s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand k k 0).ok = true
    · obtain ⟨t,run,out,_,_⟩ := expr_operand_last e k m h.sym tape spell h.lo h.pc
        good.1 rfl mode range stop good.2
      have cap : t.regs R.pc < 75672 := by rw [out.pc]; exact expr_end_bound good.1 good.2
      have keep (i : Nat) (hi : 524285 ≤ i) : t.mem i = s.mem i :=
        out.same i (.inr (by omega)) (.inr (by omega))
      have pc : 10000 ≤ t.regs R.pc := by rw [out.pc]; exact Nat.le_trans h.pc (Nat.le_add_right _ _)
      exact Stops.before run keep (next xs ys e t split spell
        (h.skip split out.p pc (fun i hi => keep i (by omega))) out.cmp cap)
    · obtain ⟨_,run,out⟩ := expr_refuse e k k h.sym tape spell h.lo h.pc rfl good
      exact ⟨_,run,out.split,out.total⟩
  · exact halt

end MalformedBranch

open MalformedBranch in
/-- At `condition`, an invalid branch line always reaches the actual guest
halt without publishing. No resource, temporary or parser success premise. -/
theorem branch_malformed (sym : Symbols d ns vs s.mem) (keys : Keys d s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (clean : ∀ tok ∈ ts, tok.1 ≠ Token.eol)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (head : s.regs R.name = s.mem (s.regs R.p)) (tight : s.mem (s.regs R.p + 1) = 0)
    (keyword : s.regs R.name = d ifKey) (bad : ¬ ∃ a x, Form ns ts (.branch a x)) :
    ∃ t, Run B.condition s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 := by
  have input : Input d ns vs s ts := ⟨sym,keys,tape,clean,lo,pc⟩
  obtain stop | ⟨us,u,rfl,start,mem,left,mode,space⟩ :=
    condition_or_halt input (head.symm.trans keyword) tight
  · exact stop
  refine Stops.before start (fun i _ => congrFun mem i) (operand left 3 mode (by decide) ?_)
  intro xs rs lhs t split lhsText here _ _
  have first : gap xs = true := by
    rw [split] at space
    cases xs with
    | nil => cases lhs <;> simp [erase,expression] at lhsText
    | cons => exact space
  obtain halt | ⟨c,g,ss,v,sep,run,same,right,tag,which⟩ := compare_or_halt here
  · exact halt
  refine Stops.before run (fun i _ => congrFun same i) (operand right 4 which (by decide) ?_)
  intro ys tail rhs w last rhsText rest cmp cap
  refine test_malformed rest c (cmp.trans tag) cap ?_
  rintro ⟨x,ending⟩
  apply bad
  refine ⟨⟨lhs,c,rhs⟩,x,xs ++ c.spelling g ++ ys,?_,xs,ys,g,rfl,first,lhsText,rhsText⟩
  rw [split,sep,last,ending]
  simp only [List.append_assoc,Branch.ending]

end FormLang.Stage2.RegisterGuest
