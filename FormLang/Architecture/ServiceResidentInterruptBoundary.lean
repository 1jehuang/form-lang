import FormLang.Architecture.ServiceResidentInterruptVisit
import FormLang.Architecture.ServiceResidentInterruptSplit
import FormLang.Architecture.ServiceResidentInterruptStep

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

/-- Between the last IRQ at this offset (if any) and the next user
instruction. The prefix and suffix share the full machine and restore.
In particular this does not interpolate between two endpoint costs. -/
structure Cut (job : Visit ram dev q c out n u z next o v w) (a : Mark) (ls rs : List (Nat × Tick)) : Prop where
  plan : events (dev.plan n) = ls ++ rs
  before : Track job.call (start dev.setup c q u) ls a
  after : Track job.call a rs (finish (dev.plan n) v w)
  future : ∀ z ∈ rs, a.index < z.1

variable {job : Visit ram dev q c out n u z next o v w}

theorem Visit.cut (job : Visit ram dev q c out n u z next o v w) (k : Nat) (le : k ≤ n) :
    ∃ a ls rs, a.index = k ∧ Cut job a ls rs := by
  obtain ⟨left,right,h,eq,earlier,atK,later,future⟩ := job.timeline.cut k (Nat.zero_le _) le
  exact ⟨_,_,_,atK,eq,earlier,later,atK.symm ▸ future⟩

theorem Cut.safe (atK : Cut job a ls rs) : Sound job.call a :=
  atK.before.safe (begin_at _)

theorem Cut.outside (atK : Cut job a ls rs) : Outside c a.cpu :=
  (enter job.entry).trans atK.safe.2

theorem Cut.ret (atK : Cut job a ls rs) (last : a.index = n) :
    rs = [] ∧ a = finish (dev.plan n) v w := atK.after.arrived atK.future last

/-- One actual user step, then the same suffix (which may start with a
switch). Without the strict inequality RET remains pending instead. -/
theorem Cut.step (atK : Cut job a ls rs) (lt : a.index < n) :
    ∃ h, Line a h ∧ h.index = a.index + 1 ∧ drive 1 a.pc a.cpu = some (h.pc,h.cpu) ∧
      Track job.call h rs (finish (dev.plan n) v w) ∧ Sound job.call h ∧ Outside c h.cpu := by
  obtain ⟨h,line,eq,run,tail⟩ := atK.after.progress atK.future lt
  have sound := atK.safe.line line
  exact ⟨_,line,eq,run,tail,sound,(enter job.entry).trans sound.2⟩

#print axioms Visit.cut
#print axioms Cut.safe
#print axioms Cut.outside
#print axioms Cut.ret
#print axioms Cut.step

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
