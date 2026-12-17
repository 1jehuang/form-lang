import FormLang.Architecture.ServiceResidentRepeatLeg
import FormLang.Architecture.ServiceResidentRepeatPrefix
import FormLang.Architecture.ServiceResidentRepeatSlice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

/-- Every packet and admission prefix preserves words away from the selected owner. -/
theorem Leg.issue_cut {ram origin h i count bank s u w b j y v f o}
    (a : Leg ram origin h i count bank s u w b j y v f o) (room : count < 2^64-1)
    (ie : Bool) (u' w' : Status) (irq : Mask.Supply) (k : Nat) (le : k ≤ o.ticks) :
    ∃ q, drive origin ie u' w' irq k (.issue (channels v) (Packet.entry o.sel)) =
      some (.issue (channels v) q) ∧ Issue.drive k (Packet.entry o.sel) = some q ∧
      ∀ p, Issue.Away o.entry.frame.owner p → q.cpu.m.mem p = o.sel.m.mem p := by
  obtain ⟨_, _, _, _, _, _, _, code, _⟩ := a.loaded.start.keep a.loaded.scan.front
  obtain ⟨_, r, _, _, g, idx, post, text, map, trail⟩ :=
    Gate.returned (x := machine y) (Issue.guard code) a.loaded.rows.sp a.pick
  have ok : Gate.Accepted (exec1 .ret r) o.sel o.entry.frame.owner :=
    ⟨text, map, g, idx.trans a.index, post, trail⟩
  have d := a.decision
  have run := (d.execute ie u' w' irq).1
  generalize o.ticks = n, o.finish = t at d run le
  cases d with
  | exhausted _ full => exact False.elim (Nat.ne_of_lt room full)
  | ready _ _ _ _ paid =>
    obtain ⟨q, prefixRun, localRun⟩ := issue_prefix run k le
    exact ⟨q, prefixRun, localRun, issue_frame paid.issue ok localRun⟩

#print axioms Leg.issue_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
