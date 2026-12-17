import FormLang.Architecture.ServiceResidentExpirationGate
import FormLang.Architecture.ServiceResidentExpirationLog
import FormLang.Architecture.ServiceResidentExpirationPrior
import FormLang.Architecture.ServiceResidentExpirationProjected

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
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {irr : Nat → Bool} {stop : XSt}
variable {job : Visit ram dev q c out n u z next o v w}

/-- A failure branch *instead* of the suffix at a charged cut. There is
no RET, publication or continuation witness on this branch. The original
plan fixes both earlier deliveries as well as the CPU at the last gate. -/
structure Fired (job : Visit ram dev q c out n u z next o v w) (a : Mark)
    (irr : Nat → Bool) (stop : XSt) : Prop where
  gate : AtGate ram dev.setup a irr stop
  prior : ∃ tick d i j k, events (dev.plan n) = [(i,tick),(i+j,d)] ∧
    Prior job.call a tick d i j k ∧ Expired.Failure job.call tick d irr i j k stop

theorem fire (cut : Cut job a ls rs) (last : a.credit = 1) (raised : irr 0 = true) :
    ∃ stop, Fired job a irr stop := by
  obtain ⟨stop,gate⟩ := retire cut.safe.1 last raised
  obtain ⟨_,size,done⟩ := count cut
  obtain ⟨tick,d,i,j,k,log,seen⟩ := prior cut.before (size.mp last)
  exact ⟨stop,gate,tick,d,i,j,k,(done last).2.1.symm.trans log,seen,failure seen gate⟩

/-- The same final restore and pending instruction fix the endpoint,
regardless of other bits of the PIC request vector. -/
theorem Fired.unique {other : Nat → Bool} {y : XSt} (hit : Fired job a irr stop)
    (more : AtGate ram dev.setup a other y) : stop = y :=
  congrArg Prod.snd (Option.some.inj (hit.gate.2.2.issued.symm.trans more.2.2.issued))

#print axioms fire
#print axioms Fired.unique

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
