import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateWire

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
variable {rows : List Row} {row : Row} {out : End}

/-- Supplying the scheduled exchange suffices, independently of later input. -/
theorem Attempt.accepted (p : Attempt ram origin h f u w n s es row) {i}
    (data : ServiceResident.Raw.Follows w row.io.rx (Traffic.exchange h.nonce (row.entry::es)))
    (poll : Traffic.Walk u row.io.reads (Traffic.exchange h.nonce (row.entry::es)) i true
      (Traffic.exchange h.nonce (row.entry::es))) : ∃ z, row.last = .ack z := by
  apply p.match_iff.mpr
  rw [Traffic.exchange, List.flatMap_cons] at data poll
  constructor
  · have ack := (Enroll.split_input (Enroll.split_input data).1).2
    simpa [Traffic.send_stream] using ack
  · rcases Enroll.partition poll with ⟨bad, _⟩ | ⟨l, _, front, _, _⟩
    · cases bad
    rcases Enroll.partition front with ⟨bad, _⟩ | ⟨j, zs, send, recv, eq⟩
    · cases bad
    cases List.append_cancel_left eq
    exact ⟨j, l, send, recv⟩

#print axioms Attempt.accepted
end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
