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

open ServiceResident.Raw (window)
open Sys.KResident (putLE)

private theorem splitWindow (d : Status) (i n m : Nat) :
    window d i (n+m) = window d i n ++ window d (i+n) m := by
  simp only [window, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.add_assoc]

private theorem encodePair (a b : UInt8) : putLE 2 (Mask.word a b) = [a,b] := by
  simp only [putLE, Mask.word, List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat']
  have := a.toNat_lt
  have hb := b.toNat_lt
  exact ⟨by omega, by omega, trivial⟩

theorem Source.input (r : Source ram x ie st d irq q v h b s j y) :
    ServiceResident.Raw.window d 0 v.rx = h.bytes ++ b.bytes := by
  obtain ⟨_,t,a,eq,_⟩ := r.origin
  obtain ⟨p,_,started,_,dec,_⟩ := a.source
  obtain ⟨_,pick⟩ := (Submit.reached started dec a.pc).1
  have mask := r.opening.bp.symm
  rw [eq] at mask
  change b.mask = t.bp at mask
  rw [pick.branch.bp, Mask.pair, started.rx] at mask
  have payload := r.opening.input
  simp [ServiceResident.Raw.Follows, Traffic.receive_stream] at payload
  rw [r.packet.reads.2.1, splitWindow, Nat.zero_add, ← payload, r.opening.index,
    splitWindow, Nat.zero_add, started.tape, List.append_assoc, Batch.bytes, mask, encodePair]
  rfl

#print axioms Source.input
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
