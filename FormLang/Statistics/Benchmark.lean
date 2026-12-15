import FormLang.Statistics.Quantile
import FormLang.Statistics.Evidence
import FormLang.Calibrate

namespace FormLang.Statistics

/-- A declared measurement context, not a certification of the device. -/
structure BenchPlatform (R : Type) where
  environment : String
  units : String
  calibration : Calib R

/-- Each error budget is in the platform's units. Overhead is nonnegative. -/
structure BenchErrors where
  clock : Nat
  overhead : Nat
  bias : Nat

/-- Rows may be indexed by trial ID, so repeated workloads need not have
identical readings. Weights are empirical multiplicities. -/
structure Benchmark {R : Type} (p : BenchPlatform R) (α W : Type) where
  trials : Law α
  workload : α → W
  reading : α → Nat
  counts : α → Cost R
  errors : BenchErrors
  source : Provenance
  environment : source.environment = p.environment
  units : source.units = p.units

namespace Benchmark
variable {R α β W : Type} {p : BenchPlatform R} (b : Benchmark p α W)

def modeled (i : α) := p.calibration.time (b.counts i)

/-- Clock error around the instrumented total, and model bias around
uninstrumented elapsed time. Neither relationship follows from the counts. -/
def Valid := ∀ i, ∃ elapsed extra : Nat,
  extra ≤ b.errors.overhead ∧
  b.reading i ≤ elapsed + extra + b.errors.clock ∧
  elapsed + extra ≤ b.reading i + b.errors.clock ∧
  elapsed ≤ b.modeled i + b.errors.bias ∧
  b.modeled i ≤ elapsed + b.errors.bias

def observed (r : Risk) := b.trials.quantile b.reading r

def lower (r : Risk) := b.observed r - (b.errors.clock + b.errors.overhead + b.errors.bias)

def upper (r : Risk) := b.observed r + b.errors.clock + b.errors.bias

def Encloses (r : Risk) :=
  b.lower r ≤ b.trials.quantile b.modeled r ∧ b.trials.quantile b.modeled r ≤ b.upper r

private theorem at_quantile (d : Law α) (f : α → Nat) (r : Risk) :
    d.Tail f (d.quantile f r) r := (d.quantile_le_iff f r _).mp (Nat.le_refl _)

/-- No independence, ordering of readings, or common overhead is required. -/
theorem enclosure (r : Risk) (h : b.Valid) : b.Encloses r := by
  constructor
  · unfold lower observed
    rw [Nat.sub_le_iff_le_add, Law.quantile_le_iff]
    apply Law.transfer (at_quantile b.trials b.modeled r)
    intro i le
    obtain ⟨_,_,a,c,_,e,_⟩ := h i
    omega
  · rw [Law.quantile_le_iff]
    unfold upper observed
    apply Law.transfer (at_quantile b.trials b.reading r)
    intro i le
    obtain ⟨_,_,_,_,c,_,e⟩ := h i
    omega

/-- Keep the reported error contract visible even after extracting a Claim. -/
def evidence (r : Risk) : Evidence True :=
  let report : Assumption := ⟨b.source.dataset ++ ": benchmark error bounds", b.Valid⟩
  .combine (.observed b.source report)
    (.proved (b.Valid → b.Encloses r) (fun _ => b.enclosure r))

variable (candidate : Benchmark p β W)

/-- A positive result compares these samples only. Overlap is inconclusive,
and different mixes can account for a regression. -/
def regression (r : Risk) := decide (b.upper r < candidate.lower r)

theorem regression_sound (r : Risk) (hb : b.Valid) (hc : candidate.Valid)
    (flag : b.regression candidate r) :
    b.trials.quantile b.modeled r < candidate.trials.quantile candidate.modeled r :=
  Nat.lt_of_le_of_lt (b.enclosure r hb).2
    (Nat.lt_of_lt_of_le (of_decide_eq_true flag) (candidate.enclosure r hc).1)

variable [DecidableEq W]

def frequency (w : W) := b.trials.data.mass fun i => decide (b.workload i = w)

private def keys := b.trials.data.map fun row => b.workload row.2

private theorem absent (w : W) (h : w ∉ b.keys) : b.frequency w = 0 := by
  unfold keys at h
  unfold frequency
  generalize b.trials.data = rows at *
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    have neq := Ne.symm h.1
    specialize ih h.2
    simpa [Dist.mass,neq] using ih

/-- Compare exact empirical proportions, not raw counts. Checking both
supports catches workloads that disappear as well as new ones. -/
def drift := (b.keys ++ candidate.keys).any fun w =>
  decide (b.frequency w * candidate.trials.total ≠ candidate.frequency w * b.trials.total)

theorem drift_iff : b.drift candidate ↔ ∃ w,
    b.frequency w * candidate.trials.total ≠ candidate.frequency w * b.trials.total := by
  simp only [drift,List.any_eq_true,decide_eq_true_eq,List.mem_append]
  constructor
  · rintro ⟨w,_,ne⟩
    exact ⟨w,ne⟩
  · rintro ⟨w,ne⟩
    refine ⟨w,?_,ne⟩
    by_cases left : w ∈ b.keys
    · exact .inl left
    right
    apply Classical.byContradiction
    intro right
    simp [b.absent w left,candidate.absent w right] at ne

end Benchmark
end FormLang.Statistics
