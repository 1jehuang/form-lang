import FormLang.Stage2.HostedCompileContinuation
import FormLang.Stage2.HostedCompileJobsRun
import FormLang.Stage2.ModuleGuestBadSafe

/-! Source refusals after a successful import resolution. The normalizer
gets the sections copied by `compile.form`. Its fetched return determines
the reply consumed by the caller, including on the default diagnostic path. -/
namespace FormLang.Stage2.HostedCompile
open ProofDriver.Budget (start)
open LinuxExec.Staging (window)
open LinuxExec (view)
open ProofImports (File Resolved)
open ProofJobs (Cells)

variable {seed : Artifact.Bytes} {files : List File} {imp root : Cells} {code n : Nat}

namespace Normalize

/-- Both section terminators and the large-mailbox selector are staged
from resolver bytes, independently of any successful plan or diagnostic. -/
theorem resolvedInput (res : Resolved true files imp root) :
    (∀ c ∈ span imp root, c < 2^64) ∧
    ModuleGuest.Input imp root (ModuleGuest.named window (start (input imp root))) := by
  obtain ⟨len,left,right⟩ := ProofImports.resolve_bounds (ProofImports.resolve_iff.mpr res)
  have bound : (span imp root).length ≤ 786434 := by
    change imp.length + root.length ≤ 786432 at len
    simp only [span,List.length_append,List.length_cons,List.length_nil]
    omega
  have finite : ∀ c ∈ span imp root, c < 2^64 :=
    List.forall_mem_append.mpr ⟨fun c hit => Nat.lt_of_le_of_lt (left c hit).2 (by decide),
      List.forall_mem_cons.mpr ⟨by decide,Large.terminated _ right⟩⟩
  obtain ⟨large,data⟩ := fresh bound finite
  exact ⟨finite,large,data⟩

/-- The section bounds come from resolution, not a successful module plan.
The same final state witnesses the replayable service and all three words. -/
theorem rejected (ok : LinuxSeed.verify seed = true)
    (res : Resolved true files imp root) (bad : ModuleGuest.Rejected imp root code n) :
    ∃ y, Returned seed 16 (input imp root) (view window y).mem ∧
      ModuleGuest.NativeDiagnostic seed window (start (input imp root)) y code n := by
  obtain ⟨finite,loaded⟩ := resolvedInput res
  obtain ⟨y,_,_,addr,steps,done⟩ := bad.fetched ok (ProofDriver.Budget.entry _) loaded
  exact ⟨y,Returned.sparse (Large.fits (a := 8500000) finite) addr steps,done⟩

end Normalize

namespace Resolve

structure ModuleFailure (seed : Artifact.Bytes) (code n : Nat) (s t : St) (es : List Event) : Prop where
  path : Run B.resolved s B.halt t es
  localCalls : Locals seed es
  commands : es.map HostPort.Event.command = [1,16]
  args : Arguments s t
  diagnostic : t.mem 75 = 27 + code
  range : 1 ≤ code ∧ code ≤ 5
  status : t.mem (16777216 + 524286) = code
  size : t.mem (16777216 + 524287) = 0
  count : t.mem (16777216 + 524285) = n

variable {s t : St} {es : List Event}

theorem ModuleFailure.bound (h : ModuleFailure seed code n s t es) :
    28 ≤ t.mem 75 ∧ t.mem 75 ≤ 32 := by
  rw [h.diagnostic]
  have := h.range
  omega

theorem ModuleFailure.nonzero (h : ModuleFailure seed code n s t es) : t.mem 75 ≠ 0 := by
  have := h.bound
  omega

/-- Keep the actual reset and the dispatch on the two staged sections.
The command list alone would not identify the input at slot 16. -/
structure ModuleFailureExact (seed : Artifact.Bytes) (imp root : Cells) (code n : Nat)
    (s t : St) (es : List Event) : Prop extends ModuleFailure seed code n s t es where
  span_bound : (Normalize.span imp root).length ≤ 786434
  dispatch : ∃ reset ev g, es = [reset,ev] ∧ HostedProof.Reset reset ∧
    HostedProof.Dispatch 16 (Normalize.input imp root) g ev

/-- Reset, dispatch 16, then silently stop. No jobs are copied and all
driver words, including the indexed resource table, survive the refusal. -/
theorem module_failure_exact (ok : LinuxSeed.verify seed = true) (h : Closed s imp root)
    (res : Resolved true files imp root) (bad : ModuleGuest.Rejected imp root code n) :
    ∃ t es, ModuleFailureExact seed imp root code n s t es := by
  obtain ⟨y,back,done⟩ := Normalize.rejected ok res bad
  let g := (view window y).mem
  obtain ⟨a,b,path,rst,dispatch⟩ := Normalize.invoke h.toInput g
  have frame := Normalize.frame h.toInput g
  have status := (frame.guest 524286 (by decide)).trans done.status
  have stop := Jobs.error frame.base status bad.nonzero
  have diag : Jobs.diagnostic code = 27 + code := by
    have := bad.range
    unfold Jobs.diagnostic
    split <;> omega
  refine ⟨_,[a,b],⟨path.thenSilent stop,?_,?_,?_,diag,bad.range,status,
    (frame.guest 524287 (by decide)).trans done.size,
    (frame.guest 524285 (by decide)).trans done.count⟩,h.bound,a,b,g,rfl,rst,dispatch⟩
  · intro ev hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact .reset rst
    · exact back.served dispatch
  · simp only [List.map_cons,List.map_nil,rst.command,dispatch.command]
  · intro i cell
    unfold DriverWord at cell
    change Isa.upd (Normalize.returned s imp root g).mem 75 (Jobs.diagnostic code) i = _
    rw [Isa.upd,ite_eq_right (by omega)]
    exact Normalize.low s imp root g (by omega) (by omega) (.inl (by omega))

theorem module_failure (ok : LinuxSeed.verify seed = true) (h : Closed s imp root)
    (res : Resolved true files imp root) (bad : ModuleGuest.Rejected imp root code n) :
    ∃ t es, ModuleFailure seed code n s t es := by
  obtain ⟨t,es,failed⟩ := module_failure_exact ok h res bad
  exact ⟨t,es,failed.toModuleFailure⟩

end Resolve
end FormLang.Stage2.HostedCompile
