import FormLang.Architecture.ServiceResidentCirculateChain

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

private theorem splice {i j l r : Nat} {pre rest : List Traffic.Op}
    (front : Traffic.Walk u i pre j true pre) (data : ServiceResident.Raw.Follows w r pre) :
    (ServiceResident.Raw.Follows w r (pre ++ rest) ∧
      Traffic.Walk u i (pre ++ rest) l true (pre ++ rest)) ↔
    ServiceResident.Raw.Follows w (r + (Traffic.stream false pre).length) rest ∧
      Traffic.Walk u j rest l true rest := by
  constructor
  · rintro ⟨raw, walk⟩
    refine ⟨(Enroll.split_input raw).2, ?_⟩
    rcases Enroll.partition walk with ⟨bad, _⟩ | ⟨k, zs, head, tail, eq⟩
    · contradiction
    · cases List.append_cancel_left eq
      rw [(front.unique head).1]
      exact tail
  · rintro ⟨raw, walk⟩
    exact ⟨data.append raw, front.append walk⟩

/-- In the fixed 64-bit projection, only the ACK advances the input cursor. -/
theorem divide {i j l r nonce : Nat}
    (front : Traffic.Walk u i (Traffic.send (e.bytes nonce) ++ Traffic.receive (e.ack nonce))
      j true (Traffic.send (e.bytes nonce) ++ Traffic.receive (e.ack nonce)))
    (data : ServiceResident.Raw.Follows w r (Traffic.receive (e.ack nonce))) :
    (ServiceResident.Raw.Follows w r (Traffic.exchange nonce (e::es)) ∧
      Traffic.Walk u i (Traffic.exchange nonce (e::es)) l true (Traffic.exchange nonce (e::es))) ↔
    ServiceResident.Raw.Follows w (r+17) (Traffic.exchange nonce es) ∧
      Traffic.Walk u j (Traffic.exchange nonce es) l true (Traffic.exchange nonce es) := by
  let pre := Traffic.send (e.bytes nonce) ++ Traffic.receive (e.ack nonce)
  have len : (Traffic.stream false pre).length = 17 := by
    simp [pre, Traffic.stream_append, Traffic.send_stream, Traffic.receive_stream, (e.length nonce).1]
  rw [show Traffic.exchange nonce (e::es) = pre ++ Traffic.exchange nonce es from rfl, ← len]
  apply splice front
  simpa only [pre, ServiceResident.Raw.Follows, Traffic.stream_append, Traffic.send_stream,
    Bool.false_eq_true, ↓reduceIte, List.nil_append] using data

#print axioms divide
end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
