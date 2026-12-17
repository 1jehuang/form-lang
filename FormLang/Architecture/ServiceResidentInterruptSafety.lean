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
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h : Mark}

theorem Sound.line (pre : Sound cl a) (tr : Line a h) : Sound cl h := by
  have count := Nat.add_sub_of_le tr.order
  cases pre.1 with
  | first frame full seg =>
    have path := ServicePilotTickSuffix.append seg tr.live
    rw [count] at path
    exact ⟨.first (tr.restore.trans frame) (tr.credit.trans full) path, reference cl path⟩
  | afterTick point =>
    obtain ⟨y, _, post, _⟩ := point.advance tr.live
    rw [count] at post
    refine ⟨.afterTick (y := y) ?_, ?_⟩
    · rw [tr.restore, tr.credit]
      exact post
    · intro addr off
      by_cases low : addr < 0x101000
      · exact (Scrub.replay_low cl point.matched.reference point.matched.sync tr.live addr low).trans
          (pre.2 addr off)
      have high : 0x117000 ≤ addr := by unfold reserved at off; omega
      exact (post.matched.sync.controller addr high).trans (reference cl post.matched.reference addr off)

#print axioms Sound.line
end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
