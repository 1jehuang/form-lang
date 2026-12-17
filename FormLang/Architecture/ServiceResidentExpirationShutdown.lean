import FormLang.Architecture.ServiceResidentExpirationFired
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
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {irr : Nat → Bool} {stop : XSt}
variable {f : Controller.Inputs} {nonce : Nat} {item : Entry} {rep : Resume.Report} {result : XSt}
variable {before : List ServiceResidentBus.Pulse} {replies : List Hardware.ServiceDma.Reply}
variable {job : Visit ram (f i) q rep.target.cpu out n u z next o v w}

/-- The post-admission ledger is already debited, but its serial still
names the preceding response. Restoration only repairs the raw table
view. Both inputs precede erasure and neither is a final CPU snapshot. -/
structure Shutdown (ram : Bytes) (before : List ServiceResidentBus.Pulse)
    (replies : List Hardware.ServiceDma.Reply) (nonce : Nat) (item : Entry)
    (rep : Resume.Report) (stop : XSt) : Prop where
  atCall : ServiceResident.Debit nonce rep.after item rep.target.cpu
  atRefusal : ServiceResident.Debit nonce rep.after item stop
  atRestore : ServiceResident.Debit nonce rep.after item (ServicePilotRestoreRaw.raw stop rep.target.cpu.m.mem)
  exposed : Probes ram before replies (bytes stop)
  code : ServiceResidentWipe.Scrub.Linked stop 0x100629 false 20521
  reset : Cleanup ram before replies (ServicePilotRestoreRaw.raw stop rep.target.cpu.m.mem)

/-- Use the witness from the interrupted cut to fix the exterior of the
refusal and restored state, not the hypothetical uninterrupted return. -/
theorem outside (cut : Cut job a ls rs) (obs : Observed (rep := rep) before replies job)
    (ext : Outside rep.target.cpu stop) : Probes ram before replies (bytes stop) := by
  refine (obs.trace cut.before).2.also (Fence.Outside.byte ?_)
  exact fun p off => (ext p off).trans (cut.outside p off).symm

#print axioms outside

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
