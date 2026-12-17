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
variable {cl : SafeCall ram s c q next b u z o n} {a e : Mark} {ts : List (Nat × Tick)}

theorem Track.bounds (path : Track cl a ts e) :
    a.index ≤ e.index ∧ e.credit + ts.length = a.credit ∧
    ∀ z ∈ ts, a.index ≤ z.1 ∧ z.1 ≤ e.index := by
  induction path with
  | done line => exact ⟨line.order, line.credit, by simp⟩
  | @tick a h l e t ts line jump _ ih =>
    obtain ⟨order, credit, bounds⟩ := ih
    have before : a.index ≤ l.index := jump.same.symm ▸ line.order
    refine ⟨Nat.le_trans before order, ?_, ?_⟩
    · rw [List.length_cons, ← Nat.add_assoc, credit, jump.debit, line.credit]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨line.order, jump.same ▸ order⟩
      · obtain ⟨lo, hi⟩ := bounds z hz
        exact ⟨Nat.le_trans before lo, hi⟩

theorem length (r : Pattern n) : (events r).length = r.count := by
  cases r <;> rfl

#print axioms Track.bounds
#print axioms length

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
