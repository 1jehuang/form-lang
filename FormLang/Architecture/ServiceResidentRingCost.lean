import FormLang.Sys.KReadyProgressResident
import FormLang.Sys.KResidentProof
import FormLang.Architecture.ServiceResidentTrafficBytes

namespace FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
open Sys.KReady.Progress (Call Round Rounds probes session_matches)
open Sys.Kernel (rec)
open Sys.KResident (Session Batch)

/-- Scheduler instruction index up to but excluding each RET. No caller,
service work or elapsed cycles are charged. -/
def cost (cs : List Call) := (cs.map fun c => 22 + 16*c.probes).sum

theorem cost_cons (c : Call) (cs : List Call) :
    cost (c :: cs) = 22 + 16*c.probes + cost cs := by
  simp only [cost, List.map_cons, List.sum_cons]

theorem cost_append (cs ds : List Call) : cost (cs ++ ds) = cost cs + cost ds := by
  simp only [cost, List.map_append, List.sum_append]

theorem cost_exact (cs : List Call) : cost cs = 22*cs.length + 16*probes cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [cost_cons, ih, List.length_cons]
    simp only [probes, List.map_cons, List.sum_cons]
    omega

theorem costs {input output h bs es u rs stop} (s : Session input output h bs es u)
    (tr : Rounds (rec 15) (bs.map Batch.mask) rs stop) :
    cost (rs.flatMap Round.calls) = 22*(u.count + bs.length) +
      16*(probes (rs.flatMap Round.hits) + 16*bs.length) ∧
    cost (rs.flatMap Round.calls) ≤ 886*bs.length := by
  have a := session_matches s tr
  have r := tr.report (by decide)
  rw [cost_exact, a.calls, r.probesAll, List.length_map]
  have hits := r.hits
  rw [a.count] at hits
  have scans := a.probes
  exact ⟨rfl, by omega⟩

/-- Maximal response length forces sixteen hits per batch, exhausting the
hit probe budget in every matching schedule. -/
theorem sharp (n : Nat) (small : 16*n < 2^64) :
    ∃ input output h bs es u, Session input output h bs es u ∧ bs.length = n ∧
      ∀ rs stop, Rounds (rec 15) (bs.map Batch.mask) rs stop →
        cost (rs.flatMap Round.calls) = 886*n := by
  obtain ⟨input, output, h, bs, es, u, _, s, len, _, _, tx⟩ := Traffic.attainable n small
  refine ⟨_, _, _, _, _, _, s, len, ?_⟩
  intro rs stop tr
  have full : u.count = 16*n := by
    rw [s.numbers.1]
    rw [s.output_length, len] at tx
    omega
  have hits := (tr.report (by decide)).hits
  rw [(session_matches s tr).count, full] at hits
  obtain ⟨eq, bound⟩ := costs s tr
  rw [len, full] at eq
  rw [len] at bound
  omega

#print axioms costs
#print axioms sharp
end FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
