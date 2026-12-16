import FormLang.Architecture.ServiceResidentGateDefs
import FormLang.Architecture.ServiceResidentSubmitNative

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

/-- The cached GP translations survive the native call and its final RET. -/
theorem mapped {y t v u cost ticks}
    (native : Sys.KReady.X64.Native (Submit.translated y t) v u cost ticks) :
    Mapped (exec1 .ret v) := by
  have start : Stable (Scheduler.prime t) (Submit.translated y t) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ret : Stable v (exec1 .ret v) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have stable := (start.trans native.stable).trans ret
  have gp := (Scheduler.warm t).gp
  refine ⟨stable.hit (gp (addr CUR) (by decide) (by decide) false), ?_⟩
  intro a lo hi w
  apply stable.hit
  apply gp <;> unfold addr Sys.KReady.X64.base <;> omega

#print axioms mapped

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
