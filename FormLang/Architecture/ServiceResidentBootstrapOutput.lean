import FormLang.Architecture.ServiceResidentBootstrapSource

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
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
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}

theorem Source.output (r : Source ram x ie st d irq q v h b s j y) :
    s.sent = Hello.bytes ++ (Enroll.marker ++ Sys.KResident.putLE 8 h.nonce) ∧
    v.sent = s.sent ∧ v.reads = j ∧ v.rx = s.rx + (Submit.packets b.packets).length := by
  obtain ⟨reads, rx, sent⟩ := r.packet.reads
  refine ⟨?_, sent, reads, rx⟩
  obtain ⟨_, t, a, eq, _⟩ := r.origin
  obtain ⟨_, _, started, _, dec, _⟩ := a.source
  obtain ⟨_, pick⟩ := (Submit.reached started dec a.pc).1
  rw [eq]
  exact pick.mask.path.effect.2.2.1.trans started.tx

#print axioms Source.output

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
