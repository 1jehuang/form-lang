import FormLang.Architecture.ServiceResidentExpirationFired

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
variable {nonce : Nat} {item : Entry} {bank : Bank}

theorem Fired.preserve (hit : Fired job a irr stop) (hi : item.frame.owner < 16)
    (paid : ServiceResident.Debit nonce bank item c) :
    ServiceResident.Debit nonce bank item stop ∧ Outside c stop ∧
    Outside stop (ServicePilotRestoreRaw.raw stop c.m.mem) := by
  obtain ⟨_, _, _, _, _, _, _, fail⟩ := hit.prior
  refine ⟨paid.frame hi ?_, Outer.expiry job.entry fail⟩
  intro p lo
  exact (fail.before p lo).trans (congrArg (fun x : XSt => x.m.mem p) job.entry.fixed)

theorem Fired.restored (hit : Fired job a irr stop) (hi : item.frame.owner < 16)
    (paid : ServiceResident.Debit nonce bank item c) :
    ServiceResident.Debit nonce bank item (ServicePilotRestoreRaw.raw stop c.m.mem) := by
  apply (hit.preserve hi paid).1.frame hi
  intro p lo
  apply ServicePilotRestoreRaw.off
  unfold ServicePilotKeptMasked.Masked
  omega

#print axioms Fired.preserve
#print axioms Fired.restored

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
