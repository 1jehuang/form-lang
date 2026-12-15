# Statistical proofs in Form

Import `FormLang.Statistics` for the Lean proof library or `FormLang` for the
library and service example. This adds no native syntax or trusted probability
oracle. A `Law α` is a finite list of weighted outcomes with positive total
weight. A `Risk` is a rational upper bound. Probabilities are compared exactly,
without rounding or sampling. A law describes a population only if the caller
can justify that interpretation.

## From a workload to a kernel cost

`Architecture.ServiceStatistics.Sample` packages a job, initial memory,
readiness proof and execution of the five compiled Form bodies. `cost_bound`
uses the service retirement proof to bound their modeled instruction count by
`19 * code.length + 1459`. For any law on these samples:

* `p99` proves a bound of 2,675 instructions if at most 1% of the weight is
  on jobs longer than 64 code words. Exactly 64 counts as short. `disclosure`
  proves that the certificate's ledger requires precisely this workload fact.
* `clean299` analyzes a **different** claim. Suppose we announce that bound
  after 299 short jobs out of 299. If the long-job indicators are independent
  draws with the modeled rate, the probability of announcing a false bound is
  at most 5%. This is not a posterior probability that the bound is true.
  `Confidence.onePercent_cutoff` checks that 298 is insufficient for this test.

Neither theorem measures a machine, establishes the sampling model, or bounds
wall time. A repeated trace need not give independent trials.

## Roadmap coverage and limits

| Items | Modules in `FormLang/Statistics` | Supported scope |
| --- | --- | --- |
| 01 to 06 | `Finite`, `Moments`, `Quantile`, `Concentration`, `IntervalLaw` | Map variables, condition on positive mass, compare joint events, propagate costs, and bound tails with Markov, Chebyshev and tilted Boolean sums. Interval probabilities use rational cuts of a Lipschitz CDF, not general measure theory. |
| 07, 17 | `Risk` | Allocate union and simultaneous error budgets without independence. Multiplying bounds needs a separate independence premise. |
| 08, 09, 42 | `Evidence` | Compose scoped claims with disclosed assumptions. Provenance is supplied, not authenticated. |
| 10 to 13 | `Confidence` | One-sided zero-failure inference, sample-size checks and finite sequential looks with explicit error spending. Not arbitrary stopping rules. |
| 14, 34, 41 | `Decision` | Bayesian updates and optimal finite experiment selection for binary tests, including collection fees and the option to decline. |
| 15, 16, 36 to 38 | `Benchmark` | Check empirical frequency drift, enclose calibrated quantiles and detect separated regressions given valid error bounds. This models trial records, not a hardware data collector. |
| 18 to 24 | `Process`, `Systems`, `Admission` | Finite transition kernels, stationary laws, backlog, redundancy, shared failures, correlated costs and per-world workload objectives. |
| 25, 26 | `Information` | Min-entropy, one-shot guessing and observer event equivalence under independent randomness. Not Shannon capacity or a proof about every physical observer. |
| 27 to 33 | `Selection`, `Profile`, `Quantile` | Choose among supplied candidates and laws by expectation, tail, worst distribution or Pareto criteria. Compilation uses existing implementation proofs. Adaptive regret needs a slack bound and does not price the selector itself. |
| 35, 39, 40 | `Admission` | Check context, freshness and supplied readings. `Qualified.guarantee` requires an existing `Released` proof, applicable evidence and a proved link to the objective for every allowed world. It does not deploy a monitor or change release policy. |

## Reproduce

```sh
lake build FormLang
scripts/check-proof.py FormLang/Statistics/*.lean FormLang/Architecture/ServiceStatistics.lean
lake env lean Audit.lean
```

The audit tests a quantile with ties and zero weight, checks when a revealing
test is worth buying, and rejects unexpected axioms in the two theorem namespaces.
