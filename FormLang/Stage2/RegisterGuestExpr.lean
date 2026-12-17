import FormLang.Stage2.RegisterGuestExprResult

/-!
# Accepted named expressions in the running assembler

Both cuts start at `expression` on the actual slot 8 tape. The hypotheses
are local: declaration fields, a token spelling, the caller's registers,
lookahead, and space. No path for a nested operand is assumed. The
scratch/depth checks `expand.ok` are characterized by `Expr.ok_iff` and
`Line.ok_iff`. File parsing, linking, publication and machine safety are
separate obligations.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedScalar ExprExec

/-- Store address, store value, comparison sides, vector address and
broadcast all leave a scalar register index, not the value at that index. -/
theorem expr_operand : ExprOperand := by
  intro d ns vs s ts e base m sym tape spell lo pc room tmp mode range stop ok
  have nz : s.regs R.mode ≠ 0 := by omega
  have sel : Select (entryState s) ts.length base base false := by
    refine ⟨⟨by intro h; contradiction, ?_⟩,rfl⟩
    exact fun hit => False.elim (nz hit.1)
  obtain ⟨t,path,out⟩ := at_entry e ⟨sym,lo,pc⟩ tape spell room tmp sel ok
  rw [internalEnd] at path
  obtain ⟨run,delta⟩ := to_result out path lo pc room stop
  have edge := dispatch (delta.mode.trans mode) range.2
  rw [ite_eq_right (show m ≠ 0 by omega)] at edge
  exact ⟨_,run.trans edge,post delta out.sp,out.item,out.tmp⟩

/-- Computed assignments redirect only their last write. A bare register,
including a self-copy, goes through `result` and emits both copy rows. -/
theorem expr_assign : ExprAssign := by
  intro d ns vs s ts dst e sym tape spell lo pc room tmp mode target lfEnd ok
  have sel : Select (entryState s) ts.length ns.length dst.val true :=
    ⟨⟨fun _ => ⟨mode,rfl,rfl,lfEnd⟩,fun _ => rfl⟩,target⟩
  by_cases bare : e.held = 0
  · obtain ⟨i,rfl⟩ := e.bare bare
    have cap : s.regs R.pc < 75536 := by omega
    have stop : s.mem (s.regs R.p + 3*ts.length) ≠ 43 ∧ s.mem (s.regs R.p + 3*ts.length) ≠ 45 := by
      rw [lfEnd]; decide
    obtain ⟨t,path,out⟩ := at_entry (.reg i) ⟨sym,lo,pc⟩ tape spell cap tmp sel rfl
    obtain ⟨run,delta⟩ := to_result out path lo pc cap stop
    have edge := dispatch (delta.mode.trans mode) (by decide)
    have space : ns.length < 27 := Nat.lt_succ_of_le sym.table.2.1
    obtain ⟨u,finish,rows,sp⟩ := ExprExec.copy (s := minus t) (base := ns.length) (src := i.val)
      out.tmp (delta.target.trans target) out.item space
    rw [Line.copy]
    exact ⟨_, (run.trans edge).trans finish, post (delta.append rows pc) (sp.trans out.sp)⟩
  · rw [Line.assign_computed _ _ bare] at room ok ⊢
    obtain ⟨t,path,out⟩ := at_entry e ⟨sym,lo,pc⟩ tape spell room tmp sel ok
    rw [endAt,ite_eq_right bare] at path
    exact ⟨t,path,post out.toDelta out.sp⟩

end FormLang.Stage2.RegisterGuest
