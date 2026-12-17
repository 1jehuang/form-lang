import FormLang.Architecture.ServiceResidentRepeat

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)

/-- Keep the actual invocation count in the fixed resident projection. -/
theorem cost {ram dev e q w c b j} (a : Reclaim.Reclaimed ram dev e q w c b j) :
    ∃ u z out steps result, Preemption.Invocation ram q c dev u z out steps ∧
      ServiceResidentReset.Complete q w c out result ∧
      Reclaim.Reset (ServiceResidentReset.prime out) result ∧
      e.response = Guest.Low.Wrapper.response result ∧
      b = ServicePilotRestoreRaw.raw result c.m.mem ∧
      j = ServiceResidentStage.cost q.code.length + (steps+3) + 4126 ∧ steps+3 ≤ 24398 := by
  obtain ⟨u,z,out,steps,result,inv,done,reset,response,restore,time⟩ := a
  exact ⟨u,z,out,steps,result,inv,done,reset,response,restore,time,inv.cost.2⟩

#print axioms cost

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
