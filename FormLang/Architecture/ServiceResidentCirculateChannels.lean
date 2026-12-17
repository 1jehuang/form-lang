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

theorem Chain.channels (p : Chain ram origin h f u w n s es first x io rows out)
    {i y dst} (ended : out = .next i y dst) :
    dst.sent = io.sent ++ (es.flatMap fun e => e.bytes h.nonce) ∧
    dst.rx = io.rx + 17*es.length ∧ io.reads+52*es.length ≤ dst.reads ∧
    dst.reads ≤ io.reads+52000000*es.length := by
  induction p with
  | done => cases ended; simp
  | full | refused => cases ended
  | more a _ ih =>
    obtain ⟨_, _, sent, rx, _, lo, hi⟩ := a.job.observed a.exchange
    obtain ⟨tail, cursor, lower, upper⟩ := ih ended
    simp only [after, List.length_cons, List.flatMap_cons] at tail cursor lower upper ⊢
    dsimp only at sent rx lo hi
    exact ⟨by rw [tail, sent, List.append_assoc], by omega, by omega, by omega⟩

#print axioms Chain.channels

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
