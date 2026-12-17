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

/-- Visible OUT forces the scan endpoint even when reads are unfaithful. -/
theorem frontier (cert : Cleanup ram before replies cpu)
    (run : executeAt cpu 0x100629 ie read after = some (u,mem,ans)) (out : u.out ≠ none) :
    10254 ≤ ticks after ∧ ∃ verdict,
      ServiceResidentWipe.observe resident false
        (ServiceResidentBus.reader read (bytes cpu) (ServiceResidentWipe.writes resident).reverse) = verdict ∧
      ServiceResidentWipe.Scrub.Last (ServiceResidentWipe.Scrub.ram (bytes cpu))
        (ServiceResidentBus.reader read (bytes cpu)) u verdict := by
  have ran := (ServiceResidentBus.cut cert.toMapped run).1
  obtain ⟨n,t,g,_⟩ := cert.toMapped.guard ie (ServiceResidentBus.reader read (bytes cpu))
  have hi := (g.exact (ticks after)).mp ⟨u,ran⟩
  have lo := Nat.le_of_not_lt (fun lt => out ((g.cuts (ticks after) u ran).2.2.1 lt))
  refine ⟨Nat.le_trans (Nat.le_add_right 10254 n) lo, ?_⟩
  rw [Nat.le_antisymm hi lo] at ran
  obtain rfl := Option.some.inj (ran.symm.trans g.done)
  generalize eq : ServiceResidentWipe.observe resident false
    (ServiceResidentBus.reader read (bytes cpu) (ServiceResidentWipe.writes resident).reverse) = verdict
  exact ⟨verdict,rfl,g.terminal verdict eq⟩

#print axioms frontier
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
