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

theorem Track.progress (path : Track cl a ts e) (future : ∀ z ∈ ts, a.index < z.1)
    (lt : a.index < e.index) : ∃ h, Line a h ∧ h.index = a.index + 1 ∧
    drive 1 a.pc a.cpu = some (h.pc, h.cpu) ∧ Track cl h ts e := by
  have step {l : Mark} (line : Line a l) (before : a.index < l.index) :
      ∃ h, Line a h ∧ h.index = a.index + 1 ∧
      drive 1 a.pc a.cpu = some (h.pc, h.cpu) ∧ Line h l := by
    obtain ⟨h, pre, idx, rest⟩ := line.split (a.index + 1) (Nat.le_succ _) before
    exact ⟨h, pre, idx, by simpa [idx] using pre.exec, rest⟩
  cases path with
  | done line =>
    obtain ⟨h, pre, idx, run, rest⟩ := step line lt
    exact ⟨h, pre, idx, run, .done rest⟩
  | tick line jump tail =>
    obtain ⟨h, pre, idx, run, rest⟩ := step line (future _ (.head _))
    exact ⟨h, pre, idx, run, .tick rest jump tail⟩

theorem Track.arrived (path : Track cl a ts e) (future : ∀ z ∈ ts, a.index < z.1)
    (eq : a.index = e.index) : ts = [] ∧ a = e := by
  have bounds := path.bounds.2.2
  cases path with
  | tick line jump tail =>
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (bounds _ (.head _)).2 (Nat.le_of_eq eq.symm)))
      (future _ (.head _)))
  | done line =>
    have run := line.exec
    rw [← eq, Nat.sub_self] at run
    change some (a.pc, a.cpu) = some (e.pc, e.cpu) at run
    have restore := line.restore.symm
    have credit := line.credit.symm
    simp only [Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨pc, cpu⟩ := run
    cases a
    cases e
    exact ⟨rfl, by congr 1 <;> assumption⟩

#print axioms Track.progress
#print axioms Track.arrived

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
