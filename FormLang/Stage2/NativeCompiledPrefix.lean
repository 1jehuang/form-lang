import FormLang.Stage2.StageOutputSafe
import FormLang.Stage2.NativeFailureSafe

/-! Safety through the native translation boundary. The Form result and
exclusive cursor have both been published; stale ELF publication is cleared. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost Front Backend.Rv64 NativeBootStub StageSafe

private def prepare : Stmt :=
  .seq (.basic (.li 1 (NativePass.elf-1))) <|
  .seq (.basic (.li 2 0)) <| .seq (.basic (.st 1 2)) <|
  .seq (.basic (.li 1 LENW)) <| .seq (.basic (.ld 3 1)) <|
  .seq (.basic (.li 8 1)) (.basic (.sub 8 8 3))

private def handoff (n : Nat) : List Instr :=
  compile prepare ++ ([.bz 8 2] ++ [.jmp (n+1)])

private theorem placement (n : Nat) :
    compile (entry n) =
      (compile (Sys.gen Validated.check) ++ compile (.ifz 23 pipeline SysCompiler.failureStmt)) ++
      handoff n := by
  simp only [entry,handoff,prepare,compile,List.append_assoc]
  rfl

private def before := compile (Sys.gen Validated.check) ++ compile (.ifz 23 pipeline SysCompiler.failureStmt)

private theorem span (v f g a b : Stmt) :
    (compile v ++ compile (.ifz 23 (.seq (.seq f g) (.ifz 23 a b)) b)).length =
      (compile v).length + ((compile b).length+2) + (compile f).length +
      (compile g).length + ((compile b).length+2) + (compile a).length := by
  simp only [compile,List.length_append,List.length_singleton]; omega

private theorem before_len : before.length = outputPC := by
  unfold before
  unfold outputPC stagePC branchPC serializedPC frontPC validatedPC
  rw [pipeline_code,span]

private theorem guard_at : CodeAt seedCode outputPC (handoff (compile body).length) := by
  have eq : seedCode = (before ++ handoff (compile body).length) ++ compile body := by
    rw [seedCode,linked,placement]; rfl
  rw [eq,← before_len]
  have h := (codeAt_self ((before ++ handoff (compile body).length) ++ compile body)).left.right
  rw [Int.zero_add] at h; exact h

private theorem guard_end : (entryPC : Int) = outputPC + (compile prepare).length + 2 := by
  have h : (compile (Sys.gen Validated.check) ++ compile (.ifz 23 pipeline SysCompiler.failureStmt)).length = outputPC := before_len
  simp only [entryPC,placement,List.length_append] at *
  simp only [handoff,List.length_append,List.length_singleton] at *
  omega

theorem guard_ready {p : Stmt} {s : MSt}
    (words : At s.mem OUT (assemble (compile p)))
    (stop : s.mem LENW = OUT + (assemble (compile p)).length)
    (limit : OUT + (assemble (compile p)).length < NativePass.elf-1) :
    Ready p (guardStart s) ∧ (guardStart s).regs 8 = 0 := by
  let u := SelfHost.Stage1.lrun prepare s
  change Ready p u ∧ u.regs 8 = 0
  have ne : LENW ≠ NativePass.elf-1 := by decide
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    have sep : OUT + i ≠ NativePass.elf-1 := by omega
    simp [u,prepare,SelfHost.Stage1.lrun,execB,SelfHost.Stage1.upd_apply,sep,words i hi]
  · simpa [u,prepare,SelfHost.Stage1.lrun,execB,SelfHost.Stage1.upd_apply,ne] using stop
  · simp [u,prepare,SelfHost.Stage1.lrun,execB,SelfHost.Stage1.upd_apply]
  · simp [u,prepare,SelfHost.Stage1.lrun,execB,SelfHost.Stage1.upd_apply,ne,stop,OUT]; omega

private theorem transition {p : Stmt} {s : MSt}
    (words : At s.mem OUT (assemble (compile p)))
    (stop : s.mem LENW = OUT + (assemble (compile p)).length)
    (limit : OUT + (assemble (compile p)).length < NativePass.elf-1) :
    ∃ u c n, SRun seedCode Resource.memoryEnd outputPC s entryPC u c n ∧ Ready p u := by
  let u := SelfHost.Stage1.lrun prepare s
  have ok : SafeLink.OK prepare s := by
    simp [prepare,SafeLink.OK,SafeLink.SafeAt,SelfHost.Stage1.lrun,execB,Resource.memoryEnd,NativePass.elf,LENW,OUT]
  have post : Ready p u ∧ u.regs 8 = 0 := guard_ready words stop limit
  have atGuard := guard_at
  unfold handoff at atGuard
  obtain ⟨c,n,run⟩ := (SafeLink.Run.lf rfl ok).link atGuard.left
  have jump : SRun seedCode Resource.memoryEnd (outputPC + (compile prepare).length) u entryPC u
      (brC + 0) (rvLen (.bz 8 2) + 0) := by
    refine .step atGuard.right.left.one (c := brC) ?_ trivial .refl
    simp only [stepI,post.2,ite_true,guard_end]
  exact ⟨u,_,_,SafeLink.append run jump,post.1⟩

theorem entry_safe {cs s p} (input : Loaded cs s) (small : ∀ v ∈ cs, v < 2^32)
    (hp : parse cs = some p) (fit : Validated.WordsFit cs) :
    ∃ t c n, SRun seedCode Resource.memoryEnd 0 s entryPC t c n ∧ Ready p t ∧
      (ReachableSafe seedCode Resource.memoryEnd 0 s ↔
        ReachableSafe seedCode Resource.memoryEnd entryPC t) := by
  obtain ⟨mid,_,_,run,words,stop⟩ := compiled_safe input small hp fit
  have limit := (Resource.layout hp input.2.1).publication
  have span := input.2.1
  unfold Resource.maxText at span
  obtain ⟨t,_,_,guard,post⟩ := transition words stop (by unfold OUT NativePass.elf; omega)
  have trace := SafeLink.append run guard
  exact ⟨t,_,_,trace,post,safe_suffix_iff trace⟩

/-- Load and boot the emitted compiler and run its decoded RV64 instructions
through the complete Form machine image, length store and native handoff.
No assumption about dynamic arithmetic or a precomputed execution trace. -/
theorem machine_compiled (counter : Nat) :
    ∃ img bootCode P t s c n v,
      image seedCode = .ok img ∧ bootWords (elf img).data.toList = some bootCode ∧
      decodePayload (elf img).data.toList = some P ∧
      run bootCode (reset (cold selfText) counter) = some t ∧
      NativeBootStub.Ready (cold selfText) t ∧
      SRun seedCode Resource.memoryEnd 0 (initialForm selfText) entryPC s c n ∧
      RSteps P 0 t.cpu (start seedCode entryPC) v n ∧
      Rel GP_VA Resource.memoryEnd s v ∧
      At (targetMemory GP_VA v) OUT (assemble seedCode) ∧
      targetMemory GP_VA v LENW = OUT + (assemble seedCode).length ∧
      targetMemory GP_VA v (NativePass.elf-1) = 0 ∧
      (ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText) ↔
       ReachableSafe seedCode Resource.memoryEnd entryPC s) := by
  have input : Loaded selfText (initialForm selfText) :=
    ⟨source_nul_free,source_length,initial_text selfText⟩
  have small : ∀ x ∈ selfText, x < 2^32 := by
    intro x hx
    obtain ⟨ch,_,rfl⟩ := List.mem_map.mp hx
    exact ch.val.toBitVec.isLt
  have hp : parse selfText = some program := source_parse
  obtain ⟨s,c,n,trace,⟨words,stop,clear⟩,suffix⟩ := entry_safe input small hp source_words
  rw [← seedCode] at words stop
  obtain ⟨P,ok,len,encoding⟩ := seed_lowered
  obtain ⟨v,exec,rel,_,_⟩ := sim ok trace _ (by decide) (Int.natCast_nonneg _) self_initial_rel
  have he := NativeElf.image_eq _ _ encoding (by rw [List.length_map,len]; decide)
  have size : P.length * 4 ≤ 0xec000 := by rw [len]; decide
  obtain ⟨t,booted,ready⟩ := boot_correct (cold selfText) counter
  refine ⟨_,_,_,t,s,c,n,v,he,reload_boot P size,decode_image ok size,booted,ready,
    trace,?_,rel,?_,(rel.mem LENW (by decide)).trans stop,
    (rel.mem (NativePass.elf-1) (by decide)).trans clear,suffix⟩
  · rw [ready.entry]; rw [Int.toNat_natCast] at exec; exact decoded_steps exec
  · intro i hi
    have bound : OUT + (assemble seedCode).length ≤ Resource.memoryEnd := by
      rw [assemble_length,seed_length]; decide
    exact (rel.mem _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi OUT) bound)).trans (words i hi)

end FormLang.Stage2.NativeBootstrap
