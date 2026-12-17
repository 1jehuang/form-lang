import FormLang.Architecture.ServiceResidentFence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotInvokeSafety (entryState)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Reference)
open Fence (Outside)

variable {ram : Bytes} {q : Request} {u : St} {c z out : XSt} {dev : Device} {n : Nat}

theorem enter (a : Reference ram q c dev u z n) : Outside c (entryState dev.setup c q u) := by
  rw [a.entry]
  obtain ⟨_, e⟩ := a.uninterrupted
  intro p off
  unfold reserved at off
  by_cases low : p < 0x101000
  · exact Scrub.guest_low e.start p low
  · exact (e.start.prepared.controller p (by omega)).trans (e.start.saved.controller p (by omega))

theorem entered (a : Invocation ram q c dev u z out n) : Outside c (guest resident c u) := by
  rw [← a.ref.entry]
  exact enter a.ref

#print axioms enter
#print axioms entered

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
