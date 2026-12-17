import FormLang.Architecture.ServiceResidentFenceRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {s : S}

/-- Exterior bytes and replies at the active cut of the fixed resident projection. -/
theorem launched {rs} (boot : Startup.Run ram cpu plan origin)
    (actual : Relay.execute origin ie st d irq q = some (.active s,rs)) :
    Alike (Nonce.Shared.traffic origin q).1 (bytes (machine s)) ∧
    rs = (Nonce.Shared.traffic origin q).2 := by
  obtain ⟨v, cut⟩ := Relay.cut boot actual
  refine ⟨?_, cut.state.replies⟩
  intro p off
  change Done.Bus.memory (.active s) p = _
  have away : ¬ServiceResidentBus.Safe p := fun h => off h.1
  rw [cut.state.state, (cut.phase.view boot).2.1, Nonce.Shared.blend, ite_eq_right away]

#print axioms launched
end FormLang.Architecture.ServiceResidentWitnessElf.Fence
