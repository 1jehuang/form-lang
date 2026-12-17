import FormLang.Architecture.ServiceResidentInterruptPreserve
import FormLang.Architecture.ServiceResidentInterruptEntry
import FormLang.Architecture.ServiceResidentInterruptRetire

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
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}

/-- The original admitted CPU, a reference used only to count and check,
the chosen timeline and the actual resumed return belong to one visit.
In particular the software interrupt uses the last restore v and not u. -/
structure Visit (ram : Bytes) (dev : Device) (q : Request) (c out : XSt) (n : Nat)
    (u : St) (z next o : XSt) (v : St) (w : XSt) : Prop where
  entry : Reference ram q c dev u z n
  call : Template ram q c dev u z n next o
  recorded : Path call (dev.plan n) v w
  timeline : Track call (start dev.setup c q u) (events (dev.plan n)) (finish (dev.plan n) v w)
  endpoint : ServicePilotRetirement.Endpoint resident q (guest resident c u) w
  completed : ServicePilotRetirement.Completed resident q (guest resident c u) w v (bytes c) dev.gf out

theorem visit (job : Invocation ram q c dev u z out n) :
    ∃ next o v w, Visit ram dev q c out n u z next o v w := by
  obtain ⟨_,_,call,_,_,path,_,_,done,exit⟩ := job.run
  exact ⟨_,_,_,_,job.ref,call,path,follow path,done,exit⟩

/-- No timer is billed as a user instruction. The cost depends on the
executed payload (including early failure), not just its admitted length. -/
theorem Visit.price (j0 : Visit ram dev q c out n u z next o v w) :
    n + 3 = 25 + Guest.meter q.input.toNat q.code ∧
    n + 3 ≤ 95*q.code.length + 78 ∧ n + 3 ≤ 24398 := by
  obtain ⟨_,run⟩ := j0.entry.uninterrupted
  exact ⟨run.run.price run.start.entry,run.cost⟩

/-- Status and both sides of the pending RET concern the *actual* state. -/
theorem Visit.last (j0 : Visit ram dev q c out n u z next o v w) :
    Sound j0.call (finish (dev.plan n) v w) ∧
    w.m.mem (BootPair.token false + 40) + (dev.plan n).count = 3 ∧
    Outside c w ∧ Outside c (leave w) := by
  have cut := j0.timeline.safe (begin_at _)
  have ext := (enter j0.entry).trans cut.2
  have credit := j0.timeline.bounds.2.1
  rw [length, ← cut.1.timer.budget] at credit
  exact ⟨cut,credit,ext,ext⟩

#print axioms visit
#print axioms Visit.price
#print axioms Visit.last

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
