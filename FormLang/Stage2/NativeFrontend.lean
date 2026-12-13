import FormLang.Stage2.NativeBootstrap
import FormLang.Stage2.Resource

/-! The production compiler up to the native translation entry. An invalid
source never reaches the backend, even when both publication slots are stale. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost SelfHost.Stage1 Front

private theorem seq_gen {a : Sys.Sys Unit} {s : Stmt} (ha : ValidationSys.Code a s)
    (b : Sys.Sys Unit) : Sys.gen (SysCodegen.thenBlock a b) = .seq s (Sys.gen b) := by
  change Stmt.seq (a ⟨16, .skip⟩).2.code (Sys.gen b (a ⟨16, .skip⟩).2.next) = _
  unfold ValidationSys.Code at ha
  rw [ha 16]

def body := Sys.gen (NativePass.translate NativeLiteral.emit NativeBranch.codegen NativeElf.package)

def guarded (t : Stmt) : Stmt :=
  .seq (.basic (.li 1 (NativePass.elf-1))) <|
  .seq (.basic (.li 2 0)) <| .seq (.basic (.st 1 2)) <|
  .seq (.basic (.li 1 LENW)) <| .seq (.basic (.ld 3 1)) <|
  .seq (.basic (.li 8 1)) <| .seq (.basic (.sub 8 8 3)) (.ifz 8 t .skip)

private theorem guard_gen (b : Sys.Sys Unit) :
    Sys.gen (NativePass.guard b) = guarded (Sys.gen b) := by rfl

theorem split_program : program = .seq (Sys.gen Validated.check)
    (.seq (.ifz 23 pipeline SysCompiler.failureStmt) (guarded body)) := by
  have hp : ValidationSys.Code SysCompiler.compiler pipeline := by
    rw [pipeline_code]; exact SysCompiler.compiler_code
  have hf : ValidationSys.Code SysCompiler.failure SysCompiler.failureStmt := by unfold ValidationSys.Code; intro n; rfl
  unfold program compiler NativePass.compiler
  rw [seq_gen Validated.check_code, seq_gen (SysCompiler.code_if 23 hp hf), guard_gen]
  rfl

private theorem rejected (t : Stmt) (s : MSt) (h : s.mem LENW = 0) :
    Runs (guarded t) s fun out => out.mem LENW = 0 ∧ out.mem (NativePass.elf-1) = 0 := by
  unfold guarded
  iterate 7 (apply Runs.seq; apply Runs.lf rfl)
  apply Runs.ifz
  · intro he
    simp [lrun,execB,upd_apply,NativePass.elf,LENW,OUT] at he
    change s.mem 2097151 = 0 at h
    simp [h] at he
  · intro _; apply Runs.lf rfl
    simp [lrun,execB,upd_apply,NativePass.elf,LENW,OUT] at *
    exact h

theorem reject_status (s : MSt) (check : Runs (Sys.gen Validated.check) s
    fun mid => mid.regs 23 ≠ 0) :
    Runs program s fun out => out.mem LENW = 0 ∧ out.mem (NativePass.elf-1) = 0 := by
  rw [split_program]
  apply Runs.seq
  apply check.mono
  intro mid bad
  apply Runs.seq
  apply Runs.ifz
  · exact fun h => (bad h).elim
  · intro _; apply Runs.lf rfl; apply rejected
    simp [SysCompiler.failureStmt,lrun,execB,upd_apply,LENW]

/-- The prefix ends just after the jump over the native body. On success
that jump is not taken. Treat it as linked code, not an isolated Sys loop. -/
def entry (n : Nat) : Stmt :=
  .seq (Sys.gen Validated.check) <| .seq (.ifz 23 pipeline SysCompiler.failureStmt) <|
  .seq (.basic (.li 1 (NativePass.elf-1))) <|
  .seq (.basic (.li 2 0)) <| .seq (.basic (.st 1 2)) <|
  .seq (.basic (.li 1 LENW)) <| .seq (.basic (.ld 3 1)) <|
  .seq (.basic (.li 8 1)) <| .seq (.basic (.sub 8 8 3)) <|
  .asm [.bz 8 2, .jmp (n+1)]

private theorem linked_body (t : Stmt) :
    compile (.seq (Sys.gen Validated.check)
      (.seq (.ifz 23 pipeline SysCompiler.failureStmt) (guarded t))) =
      compile (entry (compile t).length) ++ compile t := by
  simp only [guarded,entry,Stmt.skip,compile,List.append_assoc,List.length_nil,List.append_nil]
  rfl

theorem linked : compile program = compile (entry (compile body).length) ++ compile body := by
  rw [split_program]; exact linked_body body

def Ready (p : Stmt) (s : MSt) :=
  At s.mem OUT (assemble (compile p)) ∧ s.mem LENW = OUT + (assemble (compile p)).length ∧
    s.mem (NativePass.elf-1) = 0

private theorem take_entry (n : Nat) (s : MSt) (h : s.regs 8 = 0) :
    Runs (.asm [.bz 8 2, .jmp (n+1)]) s (fun out => out = s) := by
  refine ⟨s,brC + 0,.asm (.step (c := brC) rfl ?_ .refl),rfl⟩
  simp [stepI,h]

theorem accept_status {cs : List Nat} {p : Stmt} (hp : parse cs = some p)
    (hz : ∀ c ∈ cs, c ≠ 0) (s : MSt) (hin : At s.mem TXT (cs ++ [0]))
    (len : cs.length ≤ Resource.maxText) (check : Runs (Sys.gen Validated.check) s
      fun mid => mid.mem = s.mem ∧ mid.regs 23 = 0) (n : Nat) :
    Runs (entry n) s (Ready p) := by
  have hlen : TXT + cs.length < IN := by unfold Resource.maxText at len; unfold TXT IN; omega
  have bound := (Resource.parse_bounds hp).2.1
  unfold entry
  apply Runs.seq
  apply check.mono
  rintro mid ⟨mem,ok⟩
  apply Runs.seq
  apply Runs.ifz _ (fun h => (h ok).elim)
  intro _
  apply (pipeline_with_length cs p hp hz mid (by rw [mem]; exact hin) hlen).mono
  rintro out ⟨image,stop⟩
  iterate 7 (apply Runs.seq; apply Runs.lf rfl)
  apply (take_entry n _ ?_).mono
  · rintro _ rfl
    simp only [Ready,lrun,execB]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have ne : OUT + i ≠ NativePass.elf-1 := by
        rw [assemble_length] at hi
        unfold Resource.maxText at len; unfold OUT NativePass.elf; omega
      simp [upd_apply,ne,image i hi]
    · simpa [upd_apply,LENW,OUT,NativePass.elf] using stop
    · simp [upd_apply]
  · simp [lrun,execB,upd_apply,LENW,OUT,NativePass.elf] at stop ⊢
    omega

end FormLang.Stage2.NativeBootstrap
