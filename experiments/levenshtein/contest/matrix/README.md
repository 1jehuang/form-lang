# Legacy Form on public matrix practice

Local measurement only, not a submission. On Linux x86-64 with AVX2 and POPCNT,
from this directory:

    d=$(mktemp -d)
    ./build.sh "$d/matrix"
    taskset -c 3 python3 practice.py "$d/matrix" --runs 21

Choose an available CPU or omit taskset. Use --public DIR to point at the
public directory containing cases.py and reference.cpp. The default is
~/jcode-website/public/benchmarks/levenshtein. Only run trusted code.

The v3 driver writes `READY\n`, then makes exactly one `read(0, buf, 9979)`
and one `write(1, out, 10224)` with no other stdin/stdout calls. A short
transfer fails. The trusted timer runs from read return to answer write entry,
including parsing. The local harness uses a socket pair to avoid small stdin
pipes and does not implement the trusted timer.

Each sample launches fresh processes for the public scalar reference and the
legacy C++ driver with the Form native AVX2 kernel. Full time starts after
READY and ends after reading 2556 little-endian u32 distances. EOF and exit
checks are outside that interval. Internal time (stderr, ns) includes parsing, sorting,
optimized<>(sorted), and remapping, but excludes protocol I/O. The reported
speedup divides the two full-time medians. These are local observations, not
hardware guarantees or contest scores.

For comparison with the old video only, redirect a public practice file with
`taskset -c 3 "$d/matrix" --warm < practice.bin > answers.bin`. This emits the same answers
with READY, and prints the median of 33 calls to `optimized<>(sorted)` on
stderr in nanoseconds. This excludes input, sorting, result remapping and I/O.
Never report that number as the full competition time.

Before v3 on the Core Ultra X9 388H, public practice samples 0–4 gave warmed medians of
0.1898–0.1903 ms (median of five processes per sample). The original 72 words
measured 0.1838 ms in that run. Sample 0 measured 0.407 ms end to end in a
separate 21-process run. These are public practice observations, not scores.
