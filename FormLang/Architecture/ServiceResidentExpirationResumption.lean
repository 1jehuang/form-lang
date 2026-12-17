import FormLang.Architecture.ServiceResidentExpirationSnapshot
import FormLang.Architecture.ServiceResidentExpirationExact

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

/-- Continue from the live prefix state and memory without replaying device pulses. -/
theorem resume {rest : List Pulse} (cert : Cleanup ram before replies cpu)
    (ran : executeAt cpu 0x100629 ie faithful after = some (u,mem,ans))
    (full : ticks after + ticks rest = 20521) :
    ∃ m rs, ServiceResidentBus.run resident faithful rest u mem =
      some (ServiceResidentWipe.Scrub.final resident cpu.r false,m,rs) ∧
      Bootstrap.CleanCPU false (ServiceResidentWipe.Scrub.final resident cpu.r false) ∧
      Cleared m ∧ Probes ram (before ++ (after ++ rest)) (replies ++ (ans ++ rs)) m := by
  have len := (ServiceResidentBus.ticks_append after rest).trans full
  obtain ⟨_,finish,only⟩ := ServiceResidentBus.faithful_run cert.toMapped ie (after ++ rest)
  have done := finish len
  have sent := (only _ _ _ done).1.mpr len
  obtain ⟨clean,clear,_⟩ := (exact_run cert ie _).2.2 _ _ _ done sent
  have probes := (snapshot cert done).probes
  unfold executeAt at ran done
  rw [ServiceResidentBus.join, ran] at done
  cases h : ServiceResidentBus.run resident faithful rest u mem with
  | none => simp [bind, Option.bind, h] at done
  | some p =>
    obtain ⟨v,m,rs⟩ := p
    simp only [bind, Option.bind, h, pure, Option.some.injEq, Prod.mk.injEq] at done
    refine ⟨_,rs,?_,clean,clear,?_⟩
    · rw [← done.1, ← done.2.1]
    · rw [done.2.2]
      exact probes

#print axioms resume

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
