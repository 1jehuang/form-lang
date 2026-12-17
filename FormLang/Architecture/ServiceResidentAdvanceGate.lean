import FormLang.Architecture.ServiceResidentAdvanceRoute
import FormLang.Architecture.ServiceResidentAdvanceNative

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)

theorem guard_path {x y i} (a : Gate.Accepted x y i) :
    Route 17 (.gate (Gate.entry x)) (.gate ⟨0x11e5ad,y⟩) := by
  refine ⟨guard_run a.path.run, ?_⟩
  intro k u lt p
  obtain ⟨existsRun, _, cut⟩ := a.cut k
  cases r : Gate.run k (Gate.entry x) with
  | none => exact (existsRun.mpr (Nat.le_of_lt lt) r).elim
  | some v =>
    rw [guard_run r] at p
    cases p
    obtain ⟨_, tail, mem⟩ := cut v r
    refine ⟨fun addr _ _ => congrFun (mem lt) addr, ?_⟩
    rw [show 17-k = (16-k)+1 by omega, Gate.Trail] at tail
    exact tail.1

#print axioms guard_path

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
