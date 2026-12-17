import FormLang.Architecture.ServiceResidentInterruptUnit
import FormLang.Architecture.ServiceResidentInterruptRead
import FormLang.Architecture.ServiceResidentInterruptReturn
import FormLang.Architecture.ServiceResidentInterruptShim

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
variable {job : Visit ram dev q c out n u z next o v w}

theorem UnitAt.checked (atK : UnitAt job k pc x) :
    Outside c x ∧ ServiceResidentCalls.Fetch resident ram x ∧ 0x200000 ≤ pc ∧ pc < 0x2001a2 := by
  cases atK with
  | call => exact ⟨job.shim.1, job.shim.2.1, by decide, by decide⟩
  | invoke cut _ _ _ _ _ =>
    obtain ⟨_, _, _, lo, pos, hi⟩ := cut.safe.1.access.1
    exact ⟨cut.outside, cut.safe.1.fetch, by omega, by omega⟩
  | ret => exact ⟨job.last.2.2.1, job.last.1.1.fetch, by decide, by decide⟩
  | software => exact ⟨job.last.2.2.2, job.interrupt, by decide, by decide⟩

theorem UnitAt.limits (atK : UnitAt job k pc x) :
    k < 25 + Guest.meter q.input.toNat q.code ∧ k < 24398 := by
  rw [← job.price.1]
  exact ⟨atK.bounds, Nat.lt_of_lt_of_le atK.bounds job.price.2.2⟩

#print axioms UnitAt.checked
#print axioms UnitAt.limits

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
