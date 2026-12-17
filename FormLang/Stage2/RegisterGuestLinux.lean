import FormLang.Stage2.RegisterGuestLinuxCarry
import FormLang.Stage2.RegisterGuestScanReject
import FormLang.Stage2.RegisterGuestEmitOutput
import FormLang.Stage2.LinuxExecStage

/-!
# Physical input and output of the slot 8 assembler

`install` witnesses a private entry with the requested NUL-framed file. It
does not assert that the launcher ran. The output predicates below are on
the actual decoded RAM and register bank after RET. A bounded partial Sys
prefix on late failure is distinct from the two zero lengths on an early
failure. No output terminator is inferred.
-/
namespace FormLang.Stage2.RegisterGuest
open LinuxSeed
open LinuxExec (Window State Entry view stage)
open SelfHost (At)
open NamedScalar (sysA)

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {t : St} {xs ws text : List Nat}
  {code : List Isa.Instr}

/-- The extra cell is for the sentinel. The input need not be accepted. -/
theorem install (entry : Entry w x) (room : 524288 + xs.length < guestWords)
    (fits : ∀ c ∈ xs, c < 2^64) :
    let u := stage w x 524288 (xs ++ [0])
    Entry w u ∧ At (named w u).mem 524288 (xs ++ [0]) := by
  apply entry.staged
  · rw [List.length_append,List.length_singleton]; omega
  · exact List.forall_mem_append.mpr ⟨fits,List.forall_mem_singleton.mpr (by decide)⟩

theorem install_span (entry : Entry w x) (span : NamedParse.Span xs) :
    let u := stage w x 524288 (xs ++ [0])
    Entry w u ∧ At (named w u).mem 524288 (xs ++ [0]) := by
  apply install entry
  · have := span.2.1; unfold guestWords; omega
  · exact fun c mem => Nat.lt_of_le_of_lt (span.2.2 c mem).2 (by decide)

/-- In particular the very source identified by the Linux image check
can be installed on an arbitrary existing private frame. -/
theorem install_source (ok : verify bs = true) (entry : Entry w x) :
    let u := stage w x 524288 (source.raw ++ [0])
    Entry w u ∧ At (named w u).mem 524288 (source.raw ++ [0]) :=
  install_span entry (verified_code ok).1.1.1

namespace Invocation

theorem output (call : Invocation bs w x y t) (out : Emit.Output ws text t) :
    Emit.Output ws text (named w y) := by
  refine ⟨(call.ram _ (by decide)).trans out.split,(call.regs _).trans out.cursor,
    (call.regs _).trans out.start,call.at_mem out.bytes ?_,out.room,out.fit⟩
  rw [List.length_append]; have := out.room; have := out.fit; unfold guestWords; omega

theorem live (call : Invocation bs w x y t) (out : Emit.Live ws text t) :
    Emit.Live ws text (named w y) :=
  ⟨call.output out.toOutput,(call.ram _ (by decide)).trans out.total⟩

theorem published (call : Invocation bs w x y t) (out : Emit.Published ws text t) :
    Emit.Published ws text (named w y) :=
  ⟨call.output out.toOutput,(call.ram _ (by decide)).trans out.total⟩

theorem finished_of_bound (call : Invocation bs w x y t) (out : Emit.Finished ws text code t)
    (small : code.length < 16384) : Emit.Finished ws text code (named w y) := by
  refine ⟨call.published out.toPublished,(call.regs _).trans out.p,(call.regs _).trans out.pc,
    call.at_mem out.rows ?_⟩
  rw [Isa.assemble_length]; unfold guestWords; omega

/-- The canonical decimal text already forces the code table to fit. The
caller need not prove a separate capacity bound for the patched rows. -/
theorem finished (call : Invocation bs w x y t) (out : Emit.Finished ws (sysA code) code t) :
    Emit.Finished ws (sysA code) code (named w y) := by
  have bound := NamedScalar.pc_bound out.fit
  exact call.finished_of_bound out (by omega)

theorem result {complete : Prop} (call : Invocation bs w x y t)
    (out : Emit.Result ws (sysA code) code complete t) :
    Emit.Result ws (sysA code) code complete (named w y) := by
  cases out with
  | success bound done => exact .success bound (call.finished done)
  | failure bad stop => exact .failure bad (call.live stop)

end Invocation

theorem verified_reject (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (reject : Pass.Rejected B.entry (named w x)) :
    ∃ y t, Invocation bs w x y t ∧ (view w y).mem 524285 = 0 ∧ (view w y).mem 524287 = 0 := by
  obtain ⟨t,run,split,total⟩ := reject
  obtain ⟨y,call⟩ := verified_run ok entry safe run
  exact ⟨y,t,call,(call.ram _ (by decide)).trans split,(call.ram _ (by decide)).trans total⟩

/-- Framing and the lexical failure determine the result. No source path,
execution count, initial scratch values or branch outcomes are supplied. -/
theorem verified_scan_reject (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (nonzero : ∀ c ∈ xs, c ≠ 0) (bad : NamedControl.scan xs = none)
    (input : At (view w x).mem 524288 (xs ++ [0])) :
    ∃ y t, Invocation bs w x y t ∧ (view w y).mem 524285 = 0 ∧ (view w y).mem 524287 = 0 :=
  verified_reject ok entry safe (scan_reject nonzero bad input)

end FormLang.Stage2.RegisterGuest
