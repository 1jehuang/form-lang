# Whole-loop tuning

Run `CPU=3 experiments/utf8/tuning/run.sh` from the repository root with
history containing 16390c5. This compares that tuned release to native code
on identical warm fixtures, also checking the plain AVX2 single-step emitter.
[Times](latency.txt) are ns per call in repeated batches, not dependent-call
latency. Early rejection measures time to detect the error, not bytes scanned.

`--search` also requires GFNI, uv and an OpenCL GPU. The [carry search](../discovery/)
screened 382,205,952 expressions. [CPU replay](search.txt) tests 12 sign-mask
choices and 96 variants including window reconstruction, unrolling and
accumulator layout against the prior kernel. Rounded average with 15 reuses
the nibble constant, without a clear speed gain by itself.

[GPU scheduling](schedules.txt) sampled 262,144 register-safe orders of the
18 operations, 248,746 distinct. A readiness heuristic shortlisted 24 for
native tests against the new kernel. No consistent improvement justified
changing the order. Both search logs end each row with control time divided
by candidate time for 1 MiB and 16 KiB mixed text. These are screening
observations, not exhaustive scheduling or hardware optimality proofs.
