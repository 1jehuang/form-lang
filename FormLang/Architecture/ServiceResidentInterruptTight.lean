import FormLang.Architecture.ServiceResidentInterruptVisit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickReplay (Segment Match)
open ServicePilotTickSync (Sync)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPrefix (One Two)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Template Path Reference)
open Fence (Outside Alike Probes)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotLiveDecode (Text bytes)
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotCallWarm (prime)
open ServicePilotLoadedText (decodeAt ingress)
variable {ram : Bytes} {q : Request} {u v : St} {next z o out x w : XSt} {dev : Device} {n : Nat}

/-- Service charge for the paid row in the fixed resident projection. -/
theorem exact_price {e a result} (g : Resume.Jump ram dev x e a q out result n)
    (job : Visit ram dev q a.target.cpu out n u z next o v w) :
    a.service = ServiceResident.price q ∧ 4163 ≤ a.service ∧
    a.service ≤ 4164 + 50*q.code.length ∧ a.service ≤ 16960 ∧
    n + 3 = 25 + Guest.meter q.input.toNat q.code := by
  obtain ⟨_, run⟩ := job.entry.uninterrupted
  obtain ⟨lo, linear, hi⟩ := ServiceResident.price_bounds q run.start.entry.small
  have paid := g.price
  rw [job.price.1] at paid
  rw [paid]
  exact ⟨rfl, lo, linear, hi, job.price.1⟩

#print axioms exact_price

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
