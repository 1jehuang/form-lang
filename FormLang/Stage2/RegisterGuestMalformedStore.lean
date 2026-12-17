import FormLang.Stage2.RegisterGuestMalformedExpr
import FormLang.Stage2.RegisterGuestMalformedVectorDirect

/-!
# Malformed stores at the slot 8 address cut

Both stores run a scalar address before inspecting the source. Malformed
syntax may be detected after code has already been written, or a resource
guard may fire first. Only the two publication words are preserved here.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (MarkedRow erase)
open NamedParse (Names expression)
open NamedScalar (Expr)
open MalformedVector (Input)
open ExprExec.Malformed (punctuation)
open ScalarExec VectorExec

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {s t : St}

namespace MalformedStore

private def Stops (start : Cursor) (s : St) : Prop :=
  ∃ t, Run start s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287

private theorem before {a b : Cursor} (run : Run a s b t)
    (same : ∀ i, 524285 ≤ i → t.mem i = s.mem i) (stop : Stops b t) : Stops a s := by
  obtain ⟨u,last,split,total⟩ := stop
  exact ⟨u,run.trans last,split.trans (same _ (by decide)),total.trans (same _ (by decide))⟩

/-- Execute the spelled prefix, not just the syntax test. The second
call starts with the actual scratch register left by the first one. -/
private theorem operand {base m : Nat} (h : Input d ns vs s.mem (s.regs R.p) ts)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (tmp : s.regs R.tmp = base)
    (mode : s.regs R.mode = m) (range : 1 ≤ m ∧ m ≤ 6)
    (next : ∀ (xs ys : MarkedRow) (e : Expr ns.length true) (t : St),
      ts = xs ++ ys → erase xs = expression ns e → Input d ns vs t.mem (t.regs R.p) ys →
      1500000 ≤ t.regs R.p → 10000 ≤ t.regs R.pc → t.regs R.pc < 75672 → Stops (exprExit m) t) :
    Stops B.expression s := by
  obtain ⟨xs,ys,e,rfl,spell,stop⟩ | halt := expr_prefix_or_halt h.sym h.tape lo pc
  · have tape := h.tape
    rw [List.append_assoc] at tape
    obtain ⟨input,tail⟩ := Tape.append_iff.mp tape
    by_cases good : s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand base base 0).ok = true
    · obtain ⟨t,run,out,_,_⟩ := expr_operand_last e base m h.sym input spell lo pc good.1
        tmp mode range stop good.2
      have cap : t.regs R.pc < 75672 := by rw [out.pc]; exact expr_end_bound good.1 good.2
      have keep (i : Nat) (hi : 524285 ≤ i) : t.mem i = s.mem i :=
        out.same i (.inr (by omega)) (.inr (by omega))
      have rest : Input d ns vs t.mem (t.regs R.p) ys := by
        refine ⟨h.sym.frame fun i hi _ => keep i (by omega),?_,
          fun tok mem => h.clean tok (List.mem_append_right _ mem)⟩
        rw [out.p]
        exact tail.frame fun i hi _ => keep i (by omega)
      exact before run keep (next xs ys e t rfl spell rest (by rw [out.p]; omega)
        (by rw [out.pc]; omega) cap)
    · obtain ⟨_,run,out⟩ := expr_refuse e base base h.sym input spell lo pc tmp good
      exact ⟨_,run,out.split,out.total⟩
  · exact halt

/-- Test the close before reading the equals cell, so an LF in either
position is sufficient to reject without any assumption past the LF. -/
private theorem delimiters (h : Input d ns vs s.mem (s.regs R.p) ts) :
    Stops B.address s ∨ ∃ g j us, ts = (.sym 93,g) :: (.sym 61,j) :: us := by
  by_cases close : s.mem (s.regs R.p) = 93
  · obtain ⟨g,us,rfl⟩ := punctuation h.sym h.tape close (by decide) (by decide)
    by_cases eq : s.mem (s.regs R.p + 3) = 61
    · obtain ⟨j,ys,rfl⟩ := punctuation h.sym h.tail.tape eq (by decide) (by decide)
      exact .inr ⟨g,j,ys,rfl⟩
    · exact .inl ⟨s,Run.no (decide_eq_false (not_not_intro close))
        (Run.yes (l := .halt) (decide_eq_true eq) Run.refl),rfl,rfl⟩
  · exact .inl ⟨s,Run.yes (l := .halt) (decide_eq_true close) Run.refl,rfl,rfl⟩

/-- Unlike a vector reservation, the scalar store writes one more row
before the LF check. This cannot overwrite the offending lookahead. -/
private theorem scalar_extra (lo : 1500000 ≤ s.regs R.p) (cap : s.regs R.pc < 75672)
    (extra : s.mem (s.regs R.p) ≠ 10) : Stops B.store s := by
  obtain ⟨t,run,out,pos⟩ := store_finish (s := s) rfl rfl
  have bound : t.regs R.pc < 75676 := by rw [out.pc,List.length_singleton]; omega
  have keep (i : Nat) (hi : 524285 ≤ i) : t.mem i = s.mem i :=
    out.same i (.inr (by omega)) (.inr (by omega))
  have miss : t.mem (t.regs R.p) ≠ 10 := by rw [pos,keep _ (by omega)]; exact extra
  exact before run keep ⟨t,Run.yes (l := .halt) (decide_eq_true miss) Run.refl,rfl,rfl⟩

private theorem scalar_rhs (h : Input d ns vs s.mem (s.regs R.p) ts)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (mode : s.regs R.mode = 2)
    (bad : ¬∃ e : Expr ns.length true, erase ts = expression ns e) : Stops B.expression s := by
  refine operand h lo pc rfl mode (by decide) ?_
  intro xs ys e t row spell tail high _ cap
  apply scalar_extra high cap
  intro line
  exact bad ⟨e,by rw [row,tail.ended line,List.append_nil,spell]⟩

/-- The physical home tests force a declared vector. The source cannot
be followed by an LF. An invalid literal span may fail even earlier. -/
private theorem vector_rhs (h : Input d ns vs s.mem (s.regs R.p + 6) ts)
    (close : s.mem (s.regs R.p) = 93) (eq : s.mem (s.regs R.p + 3) = 61)
    (high : 2000000 ≤ s.mem (s.regs R.p + 6)) (field : 33 ≤ s.mem (s.mem (s.regs R.p + 6) + 3))
    (bad : ∀ (src : Fin vs.length) g, ts ≠ [(.name (vs.get src),g)]) : Stops B.address s := by
  obtain ⟨src,g,us,rfl⟩ := h.vector_name high field
  have extra : s.mem (s.regs R.p + 9) ≠ 10 := fun line => bad src g (by rw [h.tail.ended line])
  by_cases ok : Guard s
  · obtain ⟨_,run⟩ := store_end h.sym src close eq h.tape.1.code ok
    exact ⟨_,run.trans (reserve_bad extra),rfl,rfl⟩
  · let u := storeSource s (s.mem (s.mem (s.regs R.p + 6) + 3) - 33)
    have path : Run B.address s B.transfer u := by
      refine Run.no (decide_eq_false (not_not_intro close)) ?_
      refine Run.no (decide_eq_false (not_not_intro eq)) (Run.assign ?_)
      refine Run.no (decide_eq_false (Nat.not_lt.mpr high)) ?_
      exact Run.yes (l := .vector_store) (decide_eq_true field)
        (Run.assign (Run.assign (Run.label Run.refl)))
    obtain ⟨_,run,same⟩ := MalformedVector.transfer_bad (s := u) ok
    exact ⟨_,path.trans run,congrFun same _,congrFun same _⟩

private theorem source (h : Input d ns vs s.mem (s.regs R.p + 6) ts)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (close : s.mem (s.regs R.p) = 93) (eq : s.mem (s.regs R.p + 3) = 61)
    (scalar : ¬∃ e : Expr ns.length true, erase ts = expression ns e)
    (vector : ∀ (src : Fin vs.length) g, ts ≠ [(.name (vs.get src),g)]) : Stops B.address s := by
  by_cases low : s.mem (s.regs R.p + 6) < 2000000 ∨ s.mem (s.mem (s.regs R.p + 6) + 3) < 33
  · exact before (store_rhs close eq low) (fun _ _ => rfl)
      (scalar_rhs (s := rhsStart s) h (Nat.le_trans lo (Nat.le_add_right _ 6)) pc rfl scalar)
  · exact vector_rhs h close eq (Nat.le_of_not_lt fun lt => low (.inl lt))
      (Nat.le_of_not_lt fun lt => low (.inr lt)) vector

end MalformedStore

open MalformedStore in
/-- At the bracket dispatch cut, every continuation that could pass the
last LF test would spell either a scalar store or a vector store. Neither
an upper PC bound nor space for a vector record is required here. -/
theorem store_malformed (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (clean : ∀ tok ∈ ts, tok.1 ≠ .eol)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (tmp : s.regs R.tmp = ns.length)
    (tight : s.mem (s.regs R.p + 1) = 0) (headBracket : s.mem (s.regs R.p) = 91)
    (bad : ¬∃ c, NamedVector.Form ns vs ts c) :
    ∃ t, Run B.store_address s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 := by
  obtain ⟨gap,us,rfl⟩ := punctuation sym tape headBracket (by decide) (by decide)
  have zero : gap.toNat = 0 := tape.1.gap.symm.trans tight
  have noGap : gap = false := by cases gap <;> simp at zero ⊢
  subst gap
  have input : Input d ns vs s.mem (s.regs R.p) ((.sym 91,false) :: us) := ⟨sym,tape,clean⟩
  refine before (store_start s) (fun _ _ => rfl) (operand (s := addrStart s) (m := 1) input.tail
    (Nat.le_trans lo (Nat.le_add_right _ 3)) pc tmp rfl (by decide) ?_)
  intro xs ys addr t row spell rest high lower _
  obtain halt | ⟨g,j,zs,rfl⟩ := delimiters rest
  · exact halt
  refine source rest.tail.tail high lower rest.tape.1.code rest.tail.tape.1.code ?_ ?_
  · rintro ⟨val,value⟩
    apply bad
    refine ⟨.control (.scalar (.store addr val)),rfl,?_⟩
    rw [row,NamedParse.statement_store,← spell,← value]
    simp [erase]
  · rintro src k rfl
    apply bad
    refine ⟨.vector (.store addr src),?_,rfl,fun shift => nomatch shift⟩
    rw [row,NamedVector.tokens,NamedVector.address,expression,← spell]
    simp [erase]

end FormLang.Stage2.RegisterGuest
