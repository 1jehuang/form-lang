import FormLang.Architecture.ServiceKernelRun
import FormLang.Statistics.Quantile
import FormLang.Statistics.Evidence

/-! Distributional costs of the five compiled Form bodies. The workload may
correlate inputs and machine states arbitrarily. Neither the physical latency
nor the faithfulness of a supplied workload is inferred. -/
namespace FormLang.Architecture.ServiceStatistics
open ServiceKernel Statistics

structure Sample where
  n : Nat
  cap : n ≤ 65536
  job : Job n
  mem : Nat → Nat
  ready : Ready cap job mem
  run : Execution cap job mem

def length (s : Sample) := s.job.q.code.length
def instructions (s : Sample) := s.run.cost.get .instr

theorem cost_bound (s : Sample) : instructions s ≤ 19 * length s + 1459 :=
  (retire s.ready s.run).bounded

theorem percentile (d : Law Sample) (r : Risk) (n : Nat) (mix : d.Tail length n r) :
    d.quantile instructions r ≤ 19*n + 1459 := by
  rw [Law.quantile_le_iff]
  exact Law.transfer mix fun s h => Nat.le_trans (cost_bound s)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 19 h) 1459)

theorem p99 (d : Law Sample) (mix : d.Tail length 64 onePercent) :
    d.quantile instructions onePercent ≤ 2675 := percentile d onePercent 64 mix

def workload (d : Law Sample) : Assumption :=
  ⟨"SERVICE: at most 1% of jobs exceed 64 code words", d.Tail length 64 onePercent⟩

def certificate (d : Law Sample) : Evidence True :=
  .distributional [workload d] (d.quantile instructions onePercent ≤ 2675)
    (fun h _ => p99 d (h _ (List.Mem.head _)))

theorem disclosure (d : Law Sample) :
    (certificate d).toClaim.ledger.Holds ↔ d.Tail length 64 onePercent := by
  constructor
  · exact fun h => h _ (List.Mem.head _)
  · intro mix a ha
    have : a = workload d := List.mem_singleton.mp ha
    subst a; exact mix

end FormLang.Architecture.ServiceStatistics
