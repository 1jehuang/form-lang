import FormLang.Architecture.ServiceResidentBootstrapInput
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

theorem Source.parse (r : Source ram x ie st d irq q v h b s j y) (tail : List UInt8) :
    Sys.KResident.readHeader (ServiceResident.Raw.window d 0 v.rx ++ tail) =
      some (h, b.bytes ++ tail) ∧
    Sys.KResident.readBatch h h.start (b.bytes ++ tail) = some (b, tail) := by
  exact ⟨Sys.KResident.readHeader_iff.mpr ⟨r.valid, by rw [r.input, List.append_assoc]⟩,
    Sys.KResident.readBatch_iff.mpr ⟨r.opening.valid, rfl⟩⟩

theorem Source.unique (r : Source ram x ie st d irq q v h b s j y)
    {ram' x' ie' st' irq' q' v' h' b' s' j' y'}
    (a : Source ram' x' ie' st' d irq' q' v' h' b' s' j' y') (eq : v.rx = v'.rx) :
    h = h' ∧ b = b' := by
  obtain ⟨hr, br⟩ := r.parse []
  obtain ⟨ha, ba⟩ := a.parse []
  rw [eq, ha] at hr
  obtain ⟨eh, eb⟩ := Prod.mk.inj (Option.some.inj hr)
  subst h'
  rw [eb, br] at ba
  exact ⟨rfl, (Prod.mk.inj (Option.some.inj ba)).1⟩

#print axioms Source.parse
#print axioms Source.unique
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
