import FormLang.Runtime
import FormLang.Experiments.X86SliceSumFn
import FormLang.Experiments.X86PairSum

namespace FormLang.Experiments.ScalarSimdRelease
open FormLang.Runtime

/-- A rejection needs only one competing implementation and one separating
case. The profile may admit arbitrary other binaries. Empirical batch timings
are not proofs of these bounds on a profile's execution cycles. -/
theorem scalar_rejected (p : Profile) (i : p.Case) (lo hi : Nat)
    (legal : p.correct X86PairSum.certifiedBytes)
    (scalarFloor : lo ≤ p.cycles i X86SliceSumFn.certifiedBytes)
    (pairCeiling : p.cycles i X86PairSum.certifiedBytes ≤ hi) (gap : hi < lo) :
    ¬ Pointwise p X86SliceSumFn.certifiedBytes :=
  rejectsOnOneCase i legal (Nat.lt_of_le_of_lt pairCeiling (Nat.lt_of_lt_of_le gap scalarFloor))

end FormLang.Experiments.ScalarSimdRelease
