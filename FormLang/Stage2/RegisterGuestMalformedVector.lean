import FormLang.Stage2.RegisterGuestMalformedVectorOperand
import FormLang.Stage2.RegisterGuestMalformedExpr

/-!
# Malformed vector assignments in the running slot 8 assembler

The cut is after dispatch, with the destination's physical tag in `name`.
Only a bracketed RHS can emit code before rejection. Its scalar expression
may end on the wrong delimiter, fail a resource guard, or succeed and be
followed by a closing bracket and trailing tokens. The two publication
words survive every path, without any bound on the metadata cursor.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (MarkedRow erase)
open NamedParse (Names Token expression)
open NamedVector (Form Spells rhsTokens)
open VectorExec

variable {d : Dict} {ns vs : Names} {s t : St} {ts : MarkedRow} {dst : Fin vs.length}

namespace MalformedVector

private def Stops (start : Cursor) (s : St) : Prop :=
  ∃ t, Run start s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287

private theorem before {a b : Cursor} (path : Run a s b t)
    (keep : ∀ i, 75672 ≤ i → t.mem i = s.mem i) (stop : Stops b t) : Stops a s := by
  obtain ⟨_,run,split,total⟩ := stop
  exact ⟨_,path.trans run,split.trans (keep _ (by decide)),total.trans (keep _ (by decide))⟩

private theorem Denied.stops {a : Cursor} (stop : Denied a s) : Stops a s := by
  obtain ⟨_,run,same⟩ := stop
  exact ⟨_,run,congrFun same _,congrFun same _⟩

/-- `]` is tested before the literal span guard. The LF check at
`reserve` is after both, but still before the first metadata write. -/
private theorem load_suffix (h : Input d ns vs s.mem (s.regs R.p) ts)
    (bad : ∀ g, ts ≠ [(.sym 93,g)]) : Denied B.vector_load s := by
  by_cases close : s.mem (s.regs R.p) = 93
  · by_cases ok : Guard s
    · obtain ⟨_,run⟩ := load_end close ok
      obtain ⟨g,us,rfl⟩ := ExprExec.Malformed.punctuation h.sym h.tape close (by decide) (by decide)
      have extra : s.mem (s.regs R.p+3) ≠ 10 := fun line => bad g (by rw [h.tail.ended line])
      exact ⟨_,run.trans (reserve_bad extra),rfl⟩
    · have path : Run B.vector_load s B.transfer (setReg s R.op 20) :=
        Run.no (decide_eq_false (not_not_intro close)) (Run.assign (Run.jump (l := .transfer) Run.refl))
      exact Denied.before path rfl (transfer_bad ok)
  · exact ⟨s,Run.yes (l := .halt) (decide_eq_true close) Run.refl,rfl⟩

/-- A spelled prefix need not have a valid expansion. When it does,
reconstruct the remaining physical tape after the last operand write. -/
private theorem address {g : Bool} (h : Input d ns vs s.mem (s.regs R.p) ts)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (tmp : s.regs R.tmp = ns.length)
    (mode : s.regs R.mode = 5) (bad : Bad ns vs dst ((.sym 91,g) :: ts)) :
    Stops B.expression s := by
  obtain ⟨xs,ys,e,rfl,text,stop⟩ | failed := expr_prefix_or_halt h.sym h.tape lo pc
  · have tape := h.tape
    rw [List.append_assoc] at tape
    obtain ⟨input,tail⟩ := Tape.append_iff.mp tape
    by_cases good : s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand ns.length ns.length 0).ok = true
    · obtain ⟨t,run,out,_,_⟩ := expr_operand_last e ns.length 5 h.sym input text lo pc good.1
        tmp mode (by decide) stop good.2
      have cap : t.regs R.pc < 75672 := by rw [out.pc]; exact expr_end_bound good.1 good.2
      have keep (i : Nat) (hi : 75672 ≤ i) : t.mem i = s.mem i :=
        out.same i (.inr (by omega)) (.inr (by omega))
      have rest : Input d ns vs t.mem (t.regs R.p) ys := by
        refine ⟨h.sym.frame (fun i low _ => keep i (by omega)),?_,
          fun tok mem => h.clean tok (List.mem_append_right _ mem)⟩
        rw [out.p]
        exact tail.frame fun i low _ => keep i (by omega)
      refine before run keep (Denied.stops (load_suffix rest ?_))
      rintro j rfl
      refine bad (.load e) ?_ ?_
      · rw [rhsTokens,NamedVector.address,expression,← text]; simp [erase]
      · intro shift
        exact False.elim ((by decide : false ≠ true) shift)
    · obtain ⟨_,run,out⟩ := expr_refuse e ns.length ns.length h.sym input text lo pc tmp good
      exact ⟨_,run,out.split,out.total⟩
  · exact failed

private theorem reject_rhs (h : Input d ns vs s.mem (s.regs R.p) ts)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (tmp : s.regs R.tmp = ns.length)
    (name : s.regs R.name = s.mem (s.regs R.p)) (bad : Bad ns vs dst ts) : Stops rhs s := by
  by_cases load : s.regs R.name = 91
  · obtain ⟨_,_,rfl⟩ := ExprExec.Malformed.punctuation h.sym h.tape (name.symm.trans load)
      (by decide) (by decide)
    let t := setReg (setReg s R.p (s.regs R.p+3)) R.mode 5
    have path : Run rhs s B.expression t := Run.yes (l := .vector_address) (decide_eq_true load)
      (Run.assign (Run.assign (Run.jump (l := .expression) Run.refl)))
    exact before path (fun _ _ => rfl)
      (address h.tail (Nat.le_trans lo (Nat.le_add_right _ _)) pc tmp rfl bad)
  · exact (direct h name load bad).stops

end MalformedVector

open MalformedVector in
/-- Syntax complement at `vector_assignment`. A legal spelling with
insufficient resources is covered separately by `vector_refuse`. -/
theorem vector_assignment_malformed (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (clean : ∀ tok ∈ ts, tok.1 ≠ Token.eol)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (tmp : s.regs R.tmp = ns.length)
    (head : s.regs R.name = s.mem (s.regs R.p)) (tight : s.mem (s.regs R.p + 1) = 0)
    (high : 2000000 ≤ s.regs R.name) (field : 33 ≤ s.mem (s.regs R.name + 3))
    (bad : ¬∃ a, Form ns vs ts (.vector a)) :
    ∃ t, Run B.vector_assignment s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 := by
  by_cases eq : s.mem (s.regs R.p+3) = 61
  · have h : Input d ns vs s.mem (s.regs R.p) ts := ⟨sym,tape,clean⟩
    rw [head] at high field
    obtain ⟨dst,g,us,rfl⟩ := h.vector_name high field
    obtain ⟨j,rest,rfl⟩ := ExprExec.Malformed.punctuation sym h.tail.tape eq (by decide) (by decide)
    have zero : g.toNat = 0 := h.tape.1.gap.symm.trans tight
    have first : g = false := by cases g <;> first | rfl | contradiction
    have malformed : Bad ns vs dst rest := by
      intro r spell shift
      refine bad ⟨.assign dst r,?_⟩
      change Spells ns vs _ _
      exact ⟨congrArg (fun xs => Token.name (vs.get dst) :: Token.sym 61 :: xs) spell,first,shift⟩
    have id : s.mem (s.regs R.name + 3) - 33 = dst.val := by
      rw [head,h.tape.1.name.1,sym.vector,Nat.add_sub_cancel_left]
    have path : Run B.vector_assignment s rhs (onRhs s dst.val) := by
      rw [← id]
      exact Run.assign (Run.no (decide_eq_false (not_not_intro eq)) (Run.assign (Run.assign Run.refl)))
    exact before path (fun _ _ => rfl)
      (reject_rhs h.tail.tail (Nat.le_trans lo (Nat.le_add_right _ _)) pc tmp rfl malformed)
  · exact ⟨_,Run.assign (Run.yes (l := .halt) (decide_eq_true eq) Run.refl),rfl,rfl⟩

end FormLang.Stage2.RegisterGuest
