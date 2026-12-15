import FormLang.Architecture.ServiceKernelRun
import FormLang.Statistics.Quantile
import FormLang.Statistics.Evidence
import FormLang.Statistics.Confidence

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

/-- Observing a job longer than 64 words is a failure for the sampling test.
The product model is explicit. It is not inferred from a benchmark. -/
def longRate (d : Law Sample) := d.probability fun s => decide (64 < length s)

/-- Rejecting a true null: the procedure would assert the instruction p99
bound after n short jobs even though the true modeled quantile is larger. -/
def falsePass (d : Law Sample) (n : Nat) (xs : List Bool) : Bool :=
  decide (2675 < d.quantile instructions onePercent) && Confidence.clean n xs

theorem falsePass_bound (d : Law Sample) (n : Nat) (α : Risk)
    (enough : Confidence.enough onePercent α n) :
    (Confidence.iid (longRate d) n).AtMost (falsePass d n) α := by
  apply Law.weaken (Confidence.coverage (longRate d) onePercent α (Nat.le_refl n) enough)
  intro xs bad
  obtain ⟨large,clean⟩ := Bool.and_eq_true_iff.mp bad
  have exceeds : ¬ d.Tail length 64 onePercent := fun h =>
    Nat.not_le_of_lt (of_decide_eq_true large) (p99 d h)
  have ge : onePercent.num * (longRate d).den ≤ (longRate d).num * onePercent.den := by
    rw [Nat.mul_comm _ onePercent.den]
    exact Nat.le_of_lt (Nat.lt_of_not_ge exceeds)
  rw [Confidence.falseClaim,ite_eq_left ge]; exact clean

theorem clean299 (d : Law Sample) :
    (Confidence.iid (longRate d) 299).AtMost (falsePass d 299) ⟨5,100,by decide,by decide⟩ :=
  falsePass_bound d 299 _ Confidence.onePercent_cutoff.1

end FormLang.Architecture.ServiceStatistics
