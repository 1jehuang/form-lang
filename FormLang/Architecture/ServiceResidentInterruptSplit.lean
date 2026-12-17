import FormLang.Architecture.ServiceResidentInterruptLine
import FormLang.Architecture.ServiceResidentInterruptCredit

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
variable {cl : SafeCall ram s c q next b u z o n} {a e : Mark} {ts : List (Nat × Tick)}

/-- Cut after all interrupts at offset `k`, including coincident switches. -/
theorem Track.cut (path : Track cl a ts e) (k : Nat) (lo : a.index ≤ k) (hi : k ≤ e.index) :
    ∃ ls rs h, ts = ls ++ rs ∧ Track cl a ls h ∧ h.index = k ∧ Track cl h rs e ∧
      ∀ z ∈ rs, k < z.1 := by
  induction path with
  | done line =>
    obtain ⟨h, pre, atK, post⟩ := line.split k lo hi
    exact ⟨[], [], h, rfl, .done pre, atK, .done post, by simp⟩
  | @tick a h l e t ts line jump tail ih =>
    by_cases early : k < h.index
    · obtain ⟨m, pre, atK, post⟩ := line.split k lo (Nat.le_of_lt early)
      refine ⟨[], (h.index, t) :: ts, m, rfl, .done pre, atK, .tick post jump tail, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact early
      · exact Nat.lt_of_lt_of_le early (jump.same ▸ (tail.bounds.2.2 z hz).1)
    · obtain ⟨ls, rs, m, eq, pre, atK, post, strict⟩ :=
        ih (jump.same.symm ▸ Nat.le_of_not_gt early) hi
      exact ⟨(h.index, t) :: ls, rs, m, congrArg (List.cons _) eq,
        .tick line jump pre, atK, post, strict⟩

#print axioms Track.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
