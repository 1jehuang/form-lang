# Register-only AVX2 throughput

**Question:** On this captured machine, what is the steady-state user-core cycle cost per 256-bit integer vector addition for this particular round-robin loop? The workload key is `hot-register-vpaddq-ymm-120`. Inputs are logical CPU and independent accumulator count. This is not wall time or the cost of summing an array. The kernel has 120 adds per iteration; at counts not dividing 120 some accumulators receive one extra add per iteration. Loop overhead is counted; there are no array loads. No extrapolation to sibling cores, different opcode mixes or application latency.

**Protocol:** `probe.py` collects nine pinned, warmed, non-multiplexed PMU samples per case. `model.py` fits only chains 1 and 15; the simple model takes the larger of the dependency cost and the saturation cost. LLVM's Panther Lake scheduler is an independent static comparison, not an oracle for every core. `llvm_baseline.py` simulates 100 repeats of only the register-add region (no loop branch). Mean absolute relative errors on eight intermediate counts:

| CPU | Two-anchor model | LLVM baseline | Worst two-anchor error |
|---|---:|---:|---:|
|0|10.40%|18.75%|24.08%|
|4|8.04%|36.24%|30.98%|
|12|8.03%|36.29%|30.41%|

All failed our predeclared 5% worst-error criterion. Keep those failures; do not use the first model to authorize predictions. Second experiment: linearly interpolate adjacent measured medians. Predictions for chains 7, 9, 11, 13 and 14 were committed before measuring any of them. Worst errors on those five counts: 0.827%, 0.006%, 0.116% respectively. These counts all lie in the more saturated part of the curve: **not** evidence that interpolation would be this accurate near a bottleneck transition. No claim about individual trials or future maximum error.

```
python3 query.py --cpu 0 --chains 7 --workload hot-register-vpaddq-ymm-120
python3 interpolation.py score
python3 -m unittest test_model
```

**Research basis:** uops.info, *Background* (latency vs reciprocal throughput), and LLVM's *llvm-mca Command Guide* (scheduler-model assumptions). We reuse the dependency-chain methodology, not measurements from another chip. Raw data and calibration are separate from prediction; each result identifies scope, units and evidence. No production proof or trusted assumption changed.
