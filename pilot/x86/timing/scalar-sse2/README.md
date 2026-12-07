# Scalar exclusion witness, not a hardware release policy

Run from the root with `lake build FormLang.Experiments.ScalarSimdRelease` then
`python3 pilot/x86/timing/scalar-sse2/check.py /new/path.csv` on this Intel
hybrid Linux host. The check extracts both complete linked function symbols
and proves their bytes equal the scalar and SSE2 declarations before measuring.
CPU 0, hot 512-word ascending data, four offsets, 15 alternating paired
rounds per offset, 16,384 calls per counter interval. Counts include call,
wrapper and loop overhead. `cpu0.csv` stores raw counts, not hardware bounds.

The Lean theorem applies to any profile, not a whitelist of two routines. To
use it for physical CPU release still requires global task correctness under
that profile and justified cycle bounds at one common starting case. A PMU
batch does not provide those bounds. Beating scalar does not certify SSE2 as
a winner. No physical profile is registered by this experiment.
