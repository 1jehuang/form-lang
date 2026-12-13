import FormLang.Stage2.NativeMachine
import FormLang.Stage2.NativeRejectSafe

/-! A semantic boundary rather than a fixed number of trace steps. The entire
production validator is safe on every framed input, accepted or rejected. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Front SelfHost Backend.Rv64 NativeBootStub

def validatedPC := (compile (Sys.gen Validated.check)).length

private theorem check_at : CodeAt seedCode 0 (compile (Sys.gen Validated.check)) := by
  have eq : seedCode = compile (Sys.gen Validated.check) ++
      compile (.seq (.ifz 23 pipeline SysCompiler.failureStmt) (guarded body)) := by
    rw [seedCode,split_program,compile]
  rw [eq]; exact (codeAt_self _).left

theorem validator_safe {cs s} (input : Loaded cs s) (small : ∀ v ∈ cs, v < 2^32) :
    ∃ t c n, SRun seedCode Resource.memoryEnd 0 s validatedPC t c n ∧
      t.mem = s.mem ∧ (t.regs 23 = 0 ↔ Admitted cs) ∧
      (ReachableSafe seedCode Resource.memoryEnd 0 s ↔
       ReachableSafe seedCode Resource.memoryEnd validatedPC t) := by
  obtain ⟨t,run,mem,status⟩ := Validated.safe_check cs input.1 small input.2.1 s input.2.2
  obtain ⟨c,n,linked⟩ := run.link check_at
  rw [Int.zero_add] at linked
  exact ⟨t,c,n,linked,mem,status,safe_suffix_iff linked⟩

/-- The decoded RV64 image checks the entire self-source and enters the
accepted path with unchanged data memory. No fuel or checker premise. -/
theorem machine_validated (counter : Nat) :
    ∃ img bootCode P t s c n v,
      image seedCode = .ok img ∧ bootWords (elf img).data.toList = some bootCode ∧
      decodePayload (elf img).data.toList = some P ∧
      run bootCode (reset (cold selfText) counter) = some t ∧
      NativeBootStub.Ready (cold selfText) t ∧
      SRun seedCode Resource.memoryEnd 0 (initialForm selfText) validatedPC s c n ∧
      RSteps P 0 t.cpu (start seedCode validatedPC) v n ∧
      Rel GP_VA Resource.memoryEnd s v ∧ v.rd (5+23) = 0 ∧
      (∀ a < Resource.memoryEnd, targetMemory GP_VA v a = (initialForm selfText).mem a) ∧
      (ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText) ↔
       ReachableSafe seedCode Resource.memoryEnd validatedPC s) := by
  have input : Loaded selfText (initialForm selfText) :=
    ⟨source_nul_free,source_length,initial_text selfText⟩
  have small : ∀ v ∈ selfText, v < 2^32 := by
    intro x hx
    obtain ⟨ch,_,rfl⟩ := List.mem_map.mp hx
    exact ch.val.toBitVec.isLt
  obtain ⟨s,c,n,trace,mem,status,suffix⟩ := validator_safe input small
  have accepted : Admitted selfText := by
    have hp : parse selfText = some program := source_parse
    exact ⟨by rw [hp]; rfl, source_words⟩
  obtain ⟨P,ok,len,words⟩ := seed_lowered
  obtain ⟨v,exec,rel,_,_⟩ := sim ok trace _ (by decide) (Int.natCast_nonneg _) self_initial_rel
  have he := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  have size : P.length * 4 ≤ 0xec000 := by rw [len]; decide
  obtain ⟨t,booted,ready⟩ := boot_correct (cold selfText) counter
  refine ⟨_,_,_,t,s,c,n,v,he,reload_boot P size,decode_image ok size,booted,ready,
    trace,?_,rel,?_,?_,suffix⟩
  · rw [ready.entry]
    rw [Int.toNat_natCast] at exec
    exact decoded_steps exec
  · exact (rel.reg 23 (by decide)).trans (status.mpr accepted)
  · intro a ha; exact (rel.mem a ha).trans (congrFun mem a)

/-- A normal supervisor ECALL is not evidence of successful compilation. For
any framed but malformed source the actual decoded program dispatches normally,
but both zero cursors force rejection even with successful staging and rename.
There is no `ReachableSafe` premise, checker result, or execution bound. -/
theorem machine_reject {data file : Artifact.Bytes} (span : Artifact.input data = some file)
    (bad : ¬Admitted (Artifact.codes data)) (counter : Nat) :
    ∃ img bootCode trapCode P t n v u,
      image seedCode = .ok img ∧ bootWords (elf img).data.toList = some bootCode ∧
      handlerWords (elf img).data.toList = some trapCode ∧
      decodePayload (elf img).data.toList = some P ∧
      run bootCode (reset (cold (Artifact.codes data)) counter) = some t ∧
      NativeBootStub.Ready (cold (Artifact.codes data)) t ∧
      RSteps P 0 t.cpu 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      NativeMonitor.Steps trapCode (trapCSR t n) 0 v 142 u 7 ∧
      targetMemory GP_VA u LENW = 0 ∧ targetMemory GP_VA u (NativeElf.base-1) = 0 ∧
      ∀ prior stage r, NativePublication.finish (targetMemory GP_VA u) data.length prior stage r =
        (false, prior) := by
  obtain ⟨P,n,v,ok,exec,halt,form,endp⟩ := cold_reject span bad
  obtain ⟨Q,hq,len,words⟩ := seed_lowered
  have same := Except.ok.inj (hq.symm.trans ok)
  rw [same] at len words
  have he := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  have size : P.length * 4 ≤ 0xec000 := by rw [len]; decide
  obtain ⟨t,booted,ready⟩ := boot_correct (cold (Artifact.codes data)) counter
  obtain ⟨u,dispatch,_,_,_,_,mem⟩ := NativeMonitor.handler_dispatch (trapCSR t n) v
  have changed : targetMemory GP_VA u = targetMemory GP_VA v := by
    funext a; unfold targetMemory; rw [mem]
  refine ⟨_,_,_,_,t,n,v,u,he,reload_boot P size,reload_handler P size,decode_image ok size,
    booted,ready,?_,fetch_map_ecall halt,dispatch,?_,?_,?_⟩
  · rw [ready.entry]; exact decoded_steps exec
  · rw [changed]; exact form
  · rw [changed]; exact endp
  · intro prior stage r
    rw [changed,NativePublication.finish,ite_eq_right]
    intro guards
    have lo := guards.1.1
    rw [form] at lo
    exact (by decide : ¬OUT ≤ 0) lo

end FormLang.Stage2.NativeBootstrap
