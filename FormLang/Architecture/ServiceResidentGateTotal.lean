import FormLang.Architecture.ServiceResidentGateSpec
import FormLang.Architecture.ServiceResidentRingCost

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
open Sys.KReady.Progress (Round Rounds)

/-- Fixed resident instruction index including each caller RET and each
successful guard. This counts neither service work nor elapsed time. -/
def price (rs : List Round) :=
  Scheduler.cost (rs.flatMap Round.calls) + (rs.flatMap Round.calls).length +
    17*(rs.flatMap Round.hits).length

theorem bounds {ms rs stop} (tr : Rounds (Sys.Kernel.rec 15) ms rs stop) :
    335*ms.length ≤ price rs ∧ price rs ≤ 1175*ms.length := by
  have r := tr.report (by decide)
  have service := r.service
  have hits := r.hits
  have scans := r.scans
  unfold price
  rw [Scheduler.cost_exact, r.calls, r.probesAll]
  omega

theorem sharp (n : Nat) (small : 16*n < 2^64) :
    ∃ input output h bs es u, Sys.KResident.Session input output h bs es u ∧ bs.length = n ∧
      ∀ rs stop, Rounds (Sys.Kernel.rec 15) (bs.map Sys.KResident.Batch.mask) rs stop →
        price rs = 1175*n := by
  obtain ⟨_, _, _, bs, _, _, s, len, peak⟩ := Scheduler.sharp n small
  refine ⟨_, _, _, _, _, _, s, len, ?_⟩
  intro rs stop tr
  have r := tr.report (by decide)
  have full := peak rs stop tr
  have hits := r.hits
  have scans := r.scans
  rw [price, full, r.calls, List.length_map, len]
  rw [Scheduler.cost_exact, r.calls, r.probesAll, List.length_map, len] at full
  rw [List.length_map, len] at scans
  omega

#print axioms bounds
#print axioms sharp
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
