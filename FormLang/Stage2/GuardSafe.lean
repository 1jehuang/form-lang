import FormLang.Stage2.NativeSerializedPrefix
import FormLang.Stage2.ScanSafe

/-! Safe span validation and entry into stage 1 inside the native bootstrap. -/
namespace FormLang.Stage2.StageSafe
open Isa SelfHost SelfHost.Stage1 SafeLink Front Backend.Rv64 NativeBootstrap

theorem guard_safe (p : Stmt) (s : MSt) (input : At s.mem IN (ser p))
    (cursor : s.regs 2 = IN + (ser p).length) (room : IN + (ser p).length ≤ Resource.memoryEnd)
    (size : (compile p).length ≤ Resource.memoryEnd) :
    ∃ t, Run SysValidate.guardStmt s t ∧ t.regs 23 = 0 ∧ t.mem = s.mem := by
  have prep : OK SysValidate.prepareStmt s := by
    simp only [SysValidate.prepareStmt, OK, Stage1.li, addI, SafeAt, lrun, execB, upd_apply,
      Nat.reduceEqDiff, ↓reduceIte, Nat.add_zero, cursor, true_and, and_true]
    exact Nat.lt_of_le_of_lt room (by decide)
  obtain ⟨u,run,ptr,_,mem,frame⟩ := scan_safe p (lrun SysValidate.prepareStmt s) input room size (by decide : 0x1200 ≤ IN)
  have saved := frame 21 (by decide)
  simp only [SysValidate.prepareStmt, Stage1.li, addI, lrun, execB, upd_apply, Nat.reduceEqDiff,
    ↓reduceIte, Nat.add_zero, cursor] at ptr saved mem
  refine ⟨_, .seq (.lf rfl prep) (.seq run (.lf (a := SysValidate.compareStmt) rfl ?_)), ?_, mem⟩
  all_goals
    simp only [SysValidate.compareStmt, OK, subI, addI, SafeAt, lrun, execB, upd_apply,
      Nat.reduceEqDiff, ↓reduceIte, ptr, saved, Nat.sub_self, Nat.add_zero]
    <;> decide

def branchPC := serializedPC + (compile SysValidate.guardStmt).length

def stagePC := branchPC + ((compile SysCompiler.failureStmt).length + 2)

private theorem then_at {C : List Instr} {pc : Nat} {a b : Stmt}
    (h : CodeAt C pc (compile (.ifz 23 a b))) :
    CodeAt C (↑(pc + ((compile b).length + 2) : Nat)) (compile a) := by
  rw [compile] at h
  simpa [Nat.add_comm 1, Nat.add_assoc] using h.right

private theorem pipeline_at : CodeAt seedCode frontPC (compile pipeline) := by
  apply then_at (b := SysCompiler.failureStmt) (pc := validatedPC)
  have eq : seedCode = compile (Sys.gen Validated.check) ++
      (compile (.ifz 23 pipeline SysCompiler.failureStmt) ++ compile (guarded NativeBootstrap.body)) := by
    rw [seedCode,split_program,compile,compile]
  rw [eq]
  have h := (codeAt_self _).right.left (C := compile (Sys.gen Validated.check) ++
      (compile (.ifz 23 pipeline SysCompiler.failureStmt) ++ compile (guarded NativeBootstrap.body)))
  rw [Int.zero_add] at h
  exact h

private theorem guard_at : CodeAt seedCode serializedPC (compile SysValidate.guardStmt) := by
  have h := pipeline_at
  rw [pipeline_code, compile, compile] at h
  rw [serializedPC, Int.natCast_add]
  exact h.left.right

private theorem branch_at : CodeAt seedCode branchPC
    (compile (.ifz 23 (stage1 ⨾ recordLen) SysCompiler.failureStmt)) := by
  have h := pipeline_at
  rw [pipeline_code, compile, compile] at h
  have atBranch := h.right
  rw [List.length_append, Int.natCast_add, ← Int.add_assoc] at atBranch
  rw [branchPC, serializedPC, Int.natCast_add, Int.natCast_add]
  exact atBranch

theorem stage1_at : CodeAt seedCode stagePC (compile (stage1 ⨾ recordLen)) :=
  then_at branch_at

private theorem enter_stage {C : List Instr} {pc : Nat} {a b : Stmt} {s : MSt}
    (h : CodeAt C pc (compile (.ifz 23 a b))) (zero : s.regs 23 = 0) :
    ∃ c n, SRun C Resource.memoryEnd pc s (↑(pc + ((compile b).length + 2) : Nat)) s c n := by
  rw [compile] at h
  refine ⟨_,_,.step h.left.left.left.one (c := brC) ?_ trivial .refl⟩
  simp [stepI,zero]

/-- The exact validated serialization survives the guard and its success branch. -/
theorem stage1_entered {cs s p} (input : Loaded cs s) (small : ∀ v ∈ cs, v < 2^32)
    (hp : parse cs = some p) (fit : Validated.WordsFit cs) :
    ∃ t c n, SRun seedCode Resource.memoryEnd 0 s stagePC t c n ∧ At t.mem IN (ser p) ∧
      (ReachableSafe seedCode Resource.memoryEnd 0 s ↔
       ReachableSafe seedCode Resource.memoryEnd stagePC t) := by
  obtain ⟨u,_,_,pre,ast,cursor,_⟩ := serialized_safe input small hp fit
  have room := (Resource.layout hp input.2.1).input
  have size := Nat.le_trans (Resource.parse_bounds hp).2.1 input.2.1
  obtain ⟨t,run,zero,mem⟩ := guard_safe p u ast cursor
    (Nat.le_trans (Nat.le_of_lt room) (by decide)) (Nat.le_trans size (by decide))
  obtain ⟨_,_,linked⟩ := run.link guard_at
  rw [← Int.natCast_add] at linked
  obtain ⟨_,_,branch⟩ := enter_stage branch_at zero
  have trace := SafeLink.append pre (SafeLink.append linked branch)
  exact ⟨t,_,_,trace,by rw [mem]; exact ast,safe_suffix_iff trace⟩

end FormLang.Stage2.StageSafe
