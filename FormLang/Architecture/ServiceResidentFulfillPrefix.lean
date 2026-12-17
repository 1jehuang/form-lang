import FormLang.Architecture.ServiceResidentFulfillTransfer
import FormLang.Architecture.ServiceResidentFulfillMeasure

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

/-- Enrollment consumes the startup prefix at the projected read and receive counters. -/
theorem enrolled (boot : Startup.Run ram cpu plan x) (a : Enroll.Started ram x st d h s)
    (all : Supply st d irq 0 0 (schedule h bs) j) : Supply st d irq s.reads s.rx (rounds h h.start bs) j := by
  obtain ⟨k, first, rest⟩ := Supply.split (front := Traffic.startup h) (rest := rounds h h.start bs) all
  rw [a.rx, ((startup boot a).unique first.poll).1]
  simpa [Traffic.startup, Traffic.stream_append, Traffic.send_stream, Traffic.receive_stream] using rest

#print axioms enrolled
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
