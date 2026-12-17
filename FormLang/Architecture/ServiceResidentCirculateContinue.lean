import FormLang.Architecture.ServiceResidentCirculateBoundary
import FormLang.Architecture.ServiceResidentCirculateAccounts
import FormLang.Architecture.ServiceResidentCirculateTimer

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}

/-- Continue from the exact accepted ACK in the fixed 64-bit projection. -/
theorem Boundary.resume (p : Boundary ram origin h n s (e::es) x) {a}
    (job : Work ram f h.nonce n x e a) (pending : a.pending = es.map Entry.frame)
    {i r out k z} (ack : Refusal.Exchange origin a.pub u w i r out k (.ack z))
    (fit : e.number < 2^64) : Boundary ram origin h e.number a.after es (Echo.machine z) := by
  have live := job.ready ack
  rw [pending] at live
  obtain ⟨armed, clean, _, _, enabled, ports⟩ := job.post ack p.armed.toAnchor
  obtain ⟨low, idle, _⟩ := job.observed ack
  obtain ⟨obj, lit, mark, inactive⟩ := job.keep p.object p.literal p.marker p.inactive
  exact ⟨live, armed, clean.stage, (accounts job ack p.words).1, enabled.trans p.enabled,
    ports, obj.keep low, lit.keep low, mark.keep (low _ (by decide)), idle.trans inactive,
    (accepted_timer job ack p.armed.toAnchor p.metered).2, fit⟩

#print axioms Boundary.resume

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
