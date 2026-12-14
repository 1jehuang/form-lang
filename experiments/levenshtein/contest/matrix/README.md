# Legacy Form on public matrix practice

Local measurement only, not a submission. On Linux x86-64 with AVX2 and POPCNT,
from this directory:

    d=$(mktemp -d)
    ./build.sh "$d/matrix"
    taskset -c 3 python3 practice.py "$d/matrix" --runs 21

Choose an available CPU or omit taskset. Use --public DIR to point at the
public directory containing cases.py and reference.cpp. The default is
~/jcode-website/public/benchmarks/levenshtein. Only run trusted code.

Each sample launches fresh processes for the public scalar reference and the
legacy C++ driver with the Form native AVX2 kernel. Full time starts after
READY and ends after reading 2556 little-endian u32 distances. EOF and exit
checks are outside that interval. Internal time (stderr, ns) includes sorting,
optimized<>(sorted), and remapping, but excludes protocol I/O. The reported
speedup divides the two full-time medians. These are local observations, not
hardware guarantees or contest scores.
