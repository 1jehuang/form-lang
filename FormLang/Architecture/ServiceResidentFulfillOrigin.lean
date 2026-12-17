import FormLang.Architecture.ServiceResidentFulfillPick
import FormLang.Architecture.ServiceResidentFulfillPrefix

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

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {st d : Status} {irq : Mask.Supply} {h : Header} {s : S} {bs : List Batch} {j : Nat}

variable {ie : Bool} {q : List Pulse} {v y : S} {b : Batch} {k : Nat}

/-- The DMA overlay preserves both counters after the first mask choice. -/
theorem origin (boot : Startup.Run ram cpu plan x)
    (src : Source ram x ie st d irq q v h b s k y)
    (all : Supply st d irq 0 0 (schedule h (b::bs)) j) :
    Supply st d irq s.reads s.rx (following h h.start b bs) j := by
  obtain ⟨_, t, a, eq, _⟩ := src.origin
  obtain ⟨p, _, started, _, dec, _⟩ := a.source
  obtain ⟨_, pick⟩ := (Submit.reached started dec a.pc).1
  have inlet := request src.opening.valid started.installed.mask (enrolled boot started all)
  rw [eq]
  exact (inlet.picked pick).1

#print axioms origin
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
