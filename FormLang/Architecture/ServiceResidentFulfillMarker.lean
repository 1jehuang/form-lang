import FormLang.Architecture.ServiceResidentFulfillTransfer

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)

variable {ram : BootByteWalk.Bytes} {x : XSt} {h : Header} {p : Port}
variable {st d : Status} {irq : Mask.Supply} {ops : List Op} {j k : Nat}

/-- A supplied NEXT at this port leaves the remaining supply at the writer's cursors. -/
theorem written {ph} (ready : Ready ram x h p)
    (a : Supply st d irq p.io.reads p.io.rx (advance p.count ++ ops) j)
    (writer : Roundtrip.Write x p st d k ph) :
    ∃ s, ph = .send s ∧ Roundtrip.Waiting ram x h p s ∧ Supply st d irq s.reads s.rx ops j := by
  obtain ⟨_, first, rest⟩ := a.split
  cases writer with
  | sent ok =>
    refine ⟨_, rfl, (ready.sent ok).1, ?_⟩
    rw [ok.reads, ok.rx, (ok.walk.unique first.poll).1]
    simpa [advance, Traffic.send_stream] using rest
  | refused bad _ => cases (bad.walk.unique first.poll).2.1

#print axioms written

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
