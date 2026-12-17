import FormLang.Architecture.ServiceResidentRoundtripSession
import FormLang.Architecture.ServiceResidentRoundtripBytes
import FormLang.Architecture.ServiceResidentRoundtripComplete

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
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
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}
variable {xs ys : List Leg} {a : Leg}

def Leg.payload (nonce : Nat) (a : Leg) :=
  Notify.payload a.start.count ++ a.rows.flatMap (fun r => r.entry.bytes nonce)

theorem Session.output (r : Session ram origin h f u w irq p xs dst) :
    (∀ q, dst = .next q → q.io.sent = p.io.sent ++ xs.flatMap (Leg.payload h.nonce)) ∧
    (∀ t z, dst = .exit true t z → t.sent = p.io.sent ++ xs.flatMap (Leg.payload h.nonce) ++
      Sys.KResident.done (p.count + (records xs).length)) := by
  induction r with
  | nil => simp
  | last _ turn stop =>
    constructor
    · intro q e
      cases e
      exact False.elim stop
    · intro t z e
      obtain ⟨rfl, sent, _⟩ := turn.success e
      simpa [Leg.payload, records, Leg.entries] using sent
  | more _ turn _ ih =>
    have sent := (turn.transcript rfl).1
    have count := (turn.advance rfl).2.2
    constructor
    · intro q e
      rw [ih.1 q e, sent]
      simp [Leg.payload]
    · intro t z e
      rw [ih.2 t z e, sent, count]
      simp [Leg.payload, records, Leg.entries, Nat.add_assoc]

#print axioms Leg.payload
#print axioms Session.output

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
