# Native finite statistics

`./form --check FormLang/StatClients.form` checks the combined interface. For isolated endpoints use `for f in FormLang/Stat*.form; do ./form --check "$f" || exit 1; done`. `StatFinite` imports `Tail`, using its `Count`, `Cost`, `Dist`, `Cut`, event decisions and order proofs. All other imports in this family are local statistics modules. No new assumption, language primitive, registry entry or hardware approval is needed. These are checked terms, not an executable percentile calculator or a replacement for all Lean APIs.

## Reading a contract

* Require `StatLaw A d` for probabilities. This pairs generated rows (`IsDist`) with positive total weight `T = statTotal A d`. Repetitions count and zero-weight rows do not contribute. `statSum A d f` is the **numerator** of the mean, with denominator `T`. `IsCost A f` supplies generated readings for all inputs. The same denominator is why direct numerator comparisons work within a profile, not between unrelated profiles.
* Require `StatRisk p r` for a fraction `p/r` with generated counts, `0 < r` and `p ≤ r`. Instantiate `StatTail A d f r u b` with `u = mulN T p`. It says `mass(f > b) * r ≤ u` for every correct strict cut. Equality at `b` is not an exceedance. `stat_tail_cut` only needs one certified cut and also transports to larger bounds. The raw arithmetic lemmas allow arbitrary budgets and empty folds. They do not certify a probability for an empty workload.
* Apply `stat_quantile` with generated rows, readings, denominator and cleared budget. `StatFound` supplies a generated witness `q` to a continuation. `StatLeast` gives both implications `q ≤ b` iff the tail test succeeds at each generated `b`. The proof constructs a finite ceiling, decides the test and searches downward by induction. It does not assume a feasible cap or a supplied quantile. This differs from Lean's observed-value search and gives no complexity guarantee.
* `stat_admit` keeps release independent. Instantiate `T` with the whole reviewed context (artifact, platform, workload, protocol), `Checks` with the live preconditions and `costAt` with the whole artifact metric. Inputs include release for the live context, equality with the target, `first ≤ now < endN`, checks, a generated evidence derivation, its ledger and scope, and a link from its conclusion to **one cut's numeric inequality in every allowed world**. Laws and readings may vary by world. The result transports release and bounds every least quantile at the target. Existence follows separately by `stat_quantile`. No authentication, nonempty environment, measurement accuracy, model fit or cycle bound follows from a sample.

## Map from `FormLang/Statistics/*.lean`

Each row lists the checked native portion and the boundary. Names without an extension denote `.form` modules. This is a contract map, not a claim of declaration-for-declaration parity.

| Lean root | Native proof | Boundary |
| --- | --- | --- |
| Finite | `StatFinite`: generated mass, total, weighted sums, monotonicity, constant expectation. `TailDist.mass_le` supplies event weakening. | Relative counts, not a map/joint/conditional-law API. |
| Quantile | `StatQuantile`: `stat_quantile`, `stat_quantile_mono`, `stat_quantile_exact`. | Equality uses two pointwise inequalities on the same rows. Compiler correctness and any pullback of rows are caller obligations. |
| Moments | `StatMoments`: sum linearity, `stat_markov`, `stat_second_tail`. Use `statPow` under `statSum` for raw moments. | The second-moment theorem takes a nonnegative reading and an event lower bound. To use scaled deviations one must supply them. No signed covariance or automatic centering. |
| Concentration | `StatMoments.stat_chernoff`: event mass times `b^k` is bounded by the exponential sum for generated `b ≥ 1` and `E → k ≤ f`. | No tilted-half recurrence or Hoeffding constants. |
| Risk | `StatRiskBounds.stat_union`: any event covered by two failures, with arbitrary dependence. | Binary composition, no overlap credit or product rule. |
| Confidence | `StatRiskBounds.stat_spending`: combine two look budgets under a cap and a pointwise cover. Reapply for a finite tree. | Individual coverage is an input. No iid path enumeration, cutoff or inferred confidence from observations. |
| Systems | `StatRiskBounds.stat_serial`: derives the cover for a sum on shared rows from the two component cuts. | Conservative sum of failure masses, not queue conservation or incident repair. |
| Selection | `StatSelection.stat_minimize`: actual member minimizing a generated score over any pool built from a singleton and insertions. | No empty pool, cross-denominator robust or Pareto search. |
| Profile | `StatSelection.stat_profile`, `stat_profile_tail`, `stat_regret`: optimal weighted score, tail feasibility from a feasible competitor, weighted slack. | `Safe` must be proved independently for all members, including off-profile behavior. Emission and overhead accounting are external. |
| Decision | `StatSelection.stat_information`: separate minimizers for two branch losses cost no more together than any common choice on the sum. | Branch losses supplied on a common scale. No posterior or design pricing. |
| Benchmark | `StatQuantile.stat_quantile_mono` transports pointwise envelopes. `StatObservation.stat_regression` separates ordered endpoints. | Valid error envelopes required, no device model or drift detector. |
| Process | `StatObservation.stat_indicator`, `stat_kernel_total`: indicator expectation equals event mass and balanced nested row totals scale by the common row weight. | No construction of flattened transitions or stationary iteration. |
| Information | `StatObservation.stat_postprocess`: equality of event masses survives deterministic postprocessing. | `StatObsEq` quantifies over all selectors. No entropy or leakage estimate. |
| IntervalLaw | `StatObservation.stat_partition`: common-denominator CDF differences add, via proved left cancellation. | Endpoint gap equations are inputs. No arbitrary rational CDF construction. |
| Evidence | `StatAdmission.stat_sound`: induction over proved, premise-and-scope-dependent and paired evidence. Both ledgers are retained as a conjunction. | Logical obligations only, no provenance/category serialization or validation. |
| Admission | `StatAdmission.stat_expired`, `stat_admit`: expiry rejection and scoped all-world consequence described above. | Propositional window and check inputs, not a runtime monitor or permission to release. |

## Controls

`StatClients` proves the two-row law (weights 2 and 1) and rejects a positive-total claim for an empty fold. Given readings 0 and 4, the weighted sum is worse than constant 1, yet the former passes the one-third tail at zero and the latter fails. The constant's least threshold is exactly 1. The varying-reading client explicitly requires both reading equations. `stat_no_independence` refutes the product inequality for a repeated unit-mass event at total 3. `stat_expiry_control` rejects `now = endN = 2`.

Observed negative checker controls, run on separate scratch copies with unchanged proof bodies: changing `stat_sample_tail`'s cleared budget from 3 to 0, changing `stat_constant_quantile`'s witness from 1 to 0, or moving `stat_expiry_control`'s `now` from 2 to 1 each produced a type-check failure at the changed declaration. These are checker observations, distinct from the proved counterexamples above.
