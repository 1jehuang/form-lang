import FormLang.Architecture.ServiceResidentFenceWriter
import FormLang.Architecture.ServiceResidentFenceReader
import FormLang.Architecture.ServiceResidentFenceIntake

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {p : Port} {u : Scrub.S}

theorem admitted (c : Admit origin st d irq p k m s) : Outside p.cpu (machine s) := by
  cases c with
  | search write pick _ => exact (sent write).trans (masked pick.mask.path)

theorem declined (c : Refill.Outcome ram origin h i n bank s st d k (.scrub v u)) :
    Outside (machine s) (machine v) ∧ u = Done.last v false := by
  cases c with
  | abort _ denial => exact ⟨(rejected denial).2, rfl⟩

theorem quiet (c : Roundtrip.Write origin p st d k (.send s))
    (idle : Mask.Forever st d irq s) (j : Nat) :
    ∃ t, Mask.Path st d irq j s t ∧ Outside p.cpu (machine t) := by
  obtain ⟨t, path, _⟩ := idle.every j
  exact ⟨t, path, (sent c).trans (masked path)⟩

theorem parked (c : Roundtrip.Write origin p st d k (.send s))
    (miss : Mask.Stuck st d irq s n t) (j : Nat) (le : j ≤ n) :
    ∃ v, Mask.Path st d irq j s v ∧ Outside p.cpu (machine v) := by
  obtain ⟨v, path, _⟩ := miss.cuts j le
  exact ⟨v, path, (sent c).trans (masked path)⟩

#print axioms admitted
#print axioms declined
#print axioms quiet
#print axioms parked

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
