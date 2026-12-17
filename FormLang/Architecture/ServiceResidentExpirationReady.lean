import FormLang.Architecture.ServiceResidentExpirationOrigin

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

open ServiceResidentWipe.Scrub (Text Site direct_link expiration expired_ready)

/-- The stopped state retains cleanup text. Only the restored view is certified. -/
theorem linked (job : Visit ram dev q c out n u z next o v w)
    (fail : Expired.Failure job.call tick d irr i j k stop)
    (txt : ServiceResidentWipe.Scrub.Text (bytes c)) :
    ServiceResidentWipe.Scrub.Linked stop 0x100629 false 20521 ∧
    ServiceResidentBus.Certified (ServicePilotRestoreRaw.raw stop c.m.mem) 0x100629 false 20521 := by
  have stopped : Text (bytes stop) := by
    apply txt.move
    intro p hp
    exact (expiration fail p hp).trans (congrArg (fun x : XSt => x.m.mem p) job.entry.fixed)
  refine ⟨direct_link stopped, ServiceResidentBus.certify
    ⟨direct_link (stopped.move ?_), expired_ready fail _⟩⟩
  intro p hp
  apply ServicePilotRestoreRaw.off
  unfold Site at hp
  unfold ServicePilotKeptMasked.Masked
  omega

#print axioms linked

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
