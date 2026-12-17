import FormLang.Architecture.ServiceResidentExpirationBus

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed start events elapsed)
open ServiceResidentBus (Pulse Sense executeAt ticks faithful)
open ServiceResidentWipe.Scrub (S)
open Hardware.ServiceDma (Reply)
variable {ram mem : Bytes} {cpu : XSt} {before after : List Pulse}
  {ans replies : List Reply} {ie : Bool} {read : Sense} {u : S}

private theorem components {x y : S} {m n : Bytes} {r s : List Reply}
    (h : (x,m,r) = (y,n,s)) : x = y ∧ m = n :=
  ⟨congrArg Prod.fst h,congrArg (fun p => p.2.1) h⟩

/-- Faithful readback: all and only the first 20,521 CPU ticks are
defined. Device pulses may also arrive after the failure OUT. -/
theorem exact_run (cert : Cleanup ram before replies cpu) (ie : Bool) (after : List Pulse) :
    (executeAt cpu 0x100629 ie faithful after ≠ none ↔ ticks after ≤ 20521) ∧
    (ticks after = 20521 ↔ ∃ u m rs,
      executeAt cpu 0x100629 ie faithful after = some (u,m,rs) ∧ u.out ≠ none) ∧
    (∀ u m rs, executeAt cpu 0x100629 ie faithful after = some (u,m,rs) → u.out ≠ none →
      Bootstrap.CleanCPU false u ∧ Cleared m ∧
      m = wipe resident (ServiceResidentBus.traffic cpu after).1) := by
  obtain ⟨range,full,only⟩ := ServiceResidentBus.faithful_run cert.toMapped ie after
  refine ⟨range,⟨fun h => ⟨_,_,_,full h,((only _ _ _ (full h)).1.mpr h)⟩,?_⟩,?_⟩
  · rintro ⟨_,_,_,run,sent⟩
    exact (only _ _ _ run).1.mp sent
  intro u m rs run sent
  have len := (only _ _ _ run).1.mp sent
  obtain ⟨_,clean⟩ := (only _ _ _ run).2 len
  have eq := components (Option.some.inj (run.symm.trans (full len)))
  refine ⟨?_,clean,eq.2⟩
  have regs := eq.1
  rw [regs]
  exact (cert.steps ie).output.2

#print axioms exact_run

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
