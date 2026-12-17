import FormLang.Architecture.ServiceResidentFulfillSupply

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

theorem immediate (i : Nat) (ops : List Op) (irq : Mask.Supply) :
    Wakes (fun _ => 0x21) irq i ops := by
  intro pre byte post k l _ _ poll j miss
  have hit : Poll (fun _ => 0x21) k (.idle byte) (k+1) true := by
    rw [Poll, ite_eq_left (by rfl)]
    exact ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simp [Traffic.idleAt, Traffic.idle_pc]⟩
  have := (Poll.unique poll hit).1
  omega

variable {st : Status} {irq : Mask.Supply}

theorem responsive (a : Responsive.ResponsiveInput st irq) (i : Nat) (ops : List Op) :
    Wakes st irq i ops := by
  intro pre byte post k l _ _ poll j miss
  obtain ⟨n, endAt, quiet, _⟩ := Mask.low_ok poll
  apply a.wake
  intro r hr
  have : r = 0 := by omega
  subst r
  exact quiet j (by omega)

#print axioms immediate
#print axioms responsive

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
