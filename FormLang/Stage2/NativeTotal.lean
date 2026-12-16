import FormLang.Stage2.NativePassReject
import FormLang.Stage2.NativeRelocReject
import FormLang.Stage2.NativePayloadReject
import FormLang.Stage2.NativeRelocationExit
import FormLang.Stage2.NativeRejectSafe

/-! Exhaustive rejection of framed scalar input. Backend failure need not
clear LENW: a perfectly good Form image may have an invalid branch, an
unassigned register, an unsupported operation or too large an expansion.
Only the ELF cursor is needed to prevent publication of partial results. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost SafeLink Backend.Rv64

def FittingLowering (p : Stmt) := ∃ xs, lowerA (compile p) = .ok xs ∧ xs.length * 4 ≤ 0xec000

def Compiles (cs : List Nat) :=
  ∃ p, Front.parse cs = some p ∧ Validated.WordsFit cs ∧ FittingLowering p

variable {p : Stmt} {s : MSt} {cs : List Nat}

theorem backend_reject (ready : Ready p s) (small : ∀ w ∈ assemble (compile p), w < 2^64)
    (bad : ¬FittingLowering p) : ∃ t, Block body s t ∧ t.mem (NativeElf.base-1) = 0 := by
  by_cases fits : (compile p).length ≤ NativePass.maxRecords
  case neg => exact records_reject ready (Nat.lt_of_not_ge fits)
  cases lowered : lowerA (compile p) with
  | ok xs =>
    exact payload_reject ready fits lowered
      (Nat.lt_of_not_ge (fun size => bad ⟨xs,lowered,size⟩))
  | error err =>
    by_cases good : ∀ i ∈ compile p, NativePass.Admitted i
    · obtain ⟨a,t,_,prepared,ran,clear,failure⟩ := relocation_exit ready good fits small
      obtain ⟨u,second,nz,_⟩ := NativeReloc.codegen_reject
        (nextBase (NativePass.pass NativeLiteral.emit) 16) prepared fits good small lowered
      obtain ⟨_,ev⟩ := ran.eval
      obtain ⟨_,other⟩ := second.eval
      cases (ev.det other).1
      exact ⟨_,(failure nz).1,clear⟩
    · obtain ⟨input,len⟩ := save_input ready
      obtain ⟨t,run,nz,frame⟩ := NativePass.pass_reject fits input
        (by rw [assemble_length]; exact len) small good
      have failed : NativeFailure s t := ⟨t,run,frame,.inl ⟨nz,rfl⟩⟩
      obtain ⟨block,same⟩ := failed.skip_package NativeElf.package
      rw [body_eq]
      exact ⟨_,block,same.trans ready.2.2⟩

/-- Safety, termination, and the negative result for the very same fetched
seed, from arbitrary initial registers, RAM and stale publication slots. -/
theorem compile_failure (input : Loaded cs s) (small : ∀ c ∈ cs, c < 2^32) (bad : ¬Compiles cs) :
    Protected seedCode Resource.memoryEnd 0 s ∧
      ∃ t c, FetchRun s seedCode.length t c ∧ t.mem (NativeElf.base-1) = 0 ∧
        (¬Admitted cs → t.mem LENW = 0) := by
  by_cases front : Admitted cs
  · obtain ⟨p,parsed⟩ := Option.isSome_iff_exists.mp front.1
    have smallImage := Resource.image_words parsed front.2 input.2.1
    have no : ¬FittingLowering p := fun ok => bad ⟨p,parsed,front.2,ok⟩
    obtain ⟨t,block,clear⟩ := guarded_program (Q := fun t => t.mem (NativeElf.base-1) = 0)
      input small parsed front.2 (fun _ ready => backend_reject ready smallImage no)
    obtain ⟨c,_,run⟩ := block.whole
    exact ⟨block.protected,t,c,StepsF.of_steps (fetchW_load _ _ _) run.toSteps,clear,
      fun nope => (nope front).elim⟩
  · obtain ⟨t,c,run,zero,clear⟩ := reject_all input front
    exact ⟨reject_protected input small front (Nat.le_refl _),t,c,run,clear,fun _ => zero⟩

/-- The UART and finite-word restrictions now hold on every path of the
compiler on well-framed bytes, not just a successful self-compilation. -/
theorem protected_all (input : Loaded cs s) (small : ∀ c ∈ cs, c < 2^32) :
    Protected seedCode Resource.memoryEnd 0 s := by
  by_cases ok : Compiles cs
  · obtain ⟨_,parsed,fit,_,lower,size⟩ := ok
    exact admitted_protected NativeLiteral.emit_safe input small parsed fit lower size
  exact (compile_failure input small ok).1

theorem safe_all (input : Loaded cs s) (small : ∀ c ∈ cs, c < 2^32) :
    ReachableSafe seedCode Resource.memoryEnd 0 s := by
  intro q u cost i path read
  exact (protected_all input small path read).safe

end FormLang.Stage2.NativeBootstrap
