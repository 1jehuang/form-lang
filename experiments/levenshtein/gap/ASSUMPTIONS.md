
## Assumption ledger · proof models, not measured times

**Fresh nine-word table.** The interface emits at most four new pair results per round.
The proof removes 2 extra restrictions.

| Competitor restriction | Status |
|---|---|
| Use exactly our schedule | unnecessary |
| Emit at most 36 pair results | unnecessary |

The certified schedule needs 36 results and 9 rounds. Zero gap on this interface only (`Materialize.exact`).

**Radius model.** Nine arbitrary 750-byte words, one fresh table, four lanes per sweep, 64-row blocks. Each operation selects one radius for all pairs. Guards and setup are free. This is a separate model even when the measured fixture has a different shape.

* Full grid: 81,000 steps. Retained rule: Every sweep radius ≥ 704. The weaker radius ≥ 375 guard is redundant here. Removing the full-grid rule breaks the bound (`weaker_insufficient`).
* Counterexample: radius 375 is correct for every such input and saves 17,361 steps. Radius 374 saves a further 99 steps (`narrower`). Neither old floor transfers.
* Same-scope comparison, allowing all radii and adaptive guards (`progress_gap`, `upper_savings`):

| Correct radius | Steps | Sharp uniform floor | Gap to floor |
|---:|---:|---:|---:|
| 704 | 81,000 | 6,750 | 74,250 |
| 375 | 63,639 | 6,750 | 56,889 |
| 374 | 63,540 | 6,750 | 56,790 |

An all-equal input attains the uniform floor (`adaptive_price`, `uniform_ceiling`). The gap is a ceiling on possible savings, not a prediction. Next: derive input-dependent bounds or change the model.

**Machine optimality: open.** No cost-complete transfer to arbitrary native programs or CPU time is supplied. An empty extra-rule ledger never removes interface assumptions.
