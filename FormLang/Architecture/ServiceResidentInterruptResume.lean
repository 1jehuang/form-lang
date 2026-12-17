import FormLang.Architecture.ServiceResidentInterruptVisit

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

/-- Quiet continuation in the fixed 64-bit projection, not a prediction of later ticks. -/
theorem Located.remaining (loc : Located cl a) :
    a.index ≤ n ∧ ∃ last, drive (n - a.index) a.pc a.cpu = some (0x2001a1,last) ∧
      (last = z ∨ Sync a.credit z last) := by
  cases loc with
  | first _ _ seg =>
    obtain ⟨k, eq, rest⟩ := ServicePilotTickSuffix.remainder cl seg
    refine ⟨by omega, z, drive_iff.mpr ?_, Or.inl rfl⟩
    rwa [show n - a.index = k by omega]
  | afterTick point =>
    obtain ⟨k, last, eq, rest, sync⟩ :=
      ServicePilotTickReplay.remainder cl point.matched.reference point.matched.sync
    refine ⟨by omega, last, drive_iff.mpr ?_, Or.inr sync⟩
    rwa [show n - a.index = k by omega]

theorem Located.capped (loc : Located cl a) (path : drive m a.pc a.cpu = some (p,w)) :
    a.index + m ≤ n := by
  have tr := drive_iff.mp path
  cases loc with
  | first _ _ seg => exact (cl.decoded.run.every_prefix (ServicePilotTickSuffix.append seg tr)).bound
  | afterTick point =>
    obtain ⟨_, _, _, bound⟩ := point.advance tr
    exact bound

#print axioms Located.remaining
#print axioms Located.capped
end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
