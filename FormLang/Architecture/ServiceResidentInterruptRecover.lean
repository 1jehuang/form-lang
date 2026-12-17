import FormLang.Architecture.ServiceResidentInterruptTrack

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
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
variable {cl : SafeCall ram s c q next b u z o n} {a e : Mark} {ts ls rs : List (Nat × Tick)}

/-- Select by log position even when successive ticks share an offset. -/
theorem Track.event {tick : Tick} (path : Track cl a ts e) (hit : ts = ls ++ (i,tick) :: rs) :
    ∃ h l, Track cl a ls h ∧ h.index = i ∧ Change cl h tick l ∧ Track cl l rs e := by
  induction path generalizing ls with
  | done line => cases ls <;> cases hit
  | tick line jump tail ih =>
    cases ls with
    | nil =>
      cases hit
      exact ⟨_, _, .done line, rfl, jump, tail⟩
    | cons head rest =>
      obtain ⟨rfl, suffix⟩ := List.cons.inj hit
      obtain ⟨h, l, pre, idx, change, post⟩ := ih (ls := rest) suffix
      exact ⟨h, l, .tick line jump pre, idx, change, post⟩

#print axioms Track.event

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
