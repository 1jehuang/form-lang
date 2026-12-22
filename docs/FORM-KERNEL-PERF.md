# Form kernel performance: evaluator fast paths and the --check cache

Two trusted-base speedups, approved by palmtree. Neither changes a
verdict: the corpus diff below compares exit status, stdout and stderr
for every `FormLang/*.form` file against the previous host.

## Q9: whnf and conversion dispatch (bootstrap/term.form)

Profiling used a gdb PC sampler (perf and ptrace attach are unavailable),
mapping x86 slots back to IR instructions and then to term.form lines.
The cost is spread out. The largest shares were the continuation dispatch
(a linear chain of 34 equality tests, ~12%), the mode tests at each
rewrite step (~10%), memo slot hashing (~20%), iota spine walks (~7%)
and interning (~12%).

The change only reorders control flow. Each branch reaches the same
target with the same fuel, heap layout and memo behaviour:

- `rewrite` tests `sub < 5` once, then dispatches the rare modes at
  `rewrite_mode`. The plain path no longer runs four failed tests.
- `result` dispatch is a range tree (`result_low` < 8, `result_mid` < 20,
  `result_zero`). An unknown code still rejects.
- `memo_children`, `left_done` and the intern tag test use range tests.
- The `iota_major` and `iota_spine` loop heads test the common case first.

Observed (PrimeFetchA, pinned to one P-core, deterministic counters):
47.59 G to 39.94 G instructions and 8.15 G to 6.95 G cycles, about 15%.

## Q4: --check verdict cache (bootstrap/compile.form)

Plain `form --check FILE` (not `--unverified`, not a pinned architecture,
not `--eval`, filters, builds or audits) consults `.form-cache/` in the
working directory once the import closure is resolved.

- Entry name: a rolling hash of the closure (mod 2^32 - 5) and the
  closure length, in hex. It only names the file and is never trusted.
  A collision only overwrites an entry, causing a later recheck.
- Entry content (8-byte words): magic, the stat identity of
  `/proc/self/exe` (device, inode, size, mtime and ctime with
  nanoseconds), closure length, report length, the resolved closure
  exactly as read (every module, stem and byte), and the report printed
  on success (up to 1 MiB, larger reports are not stored).
- Hit: identity equal and every closure byte equal, and the file size
  exactly matches the header. The cached report is printed and the run
  succeeds without the kernel. Anything else (missing, short, garbage,
  other binary, touched binary, edited import or root) rechecks fully.
- Store: only after a successful check that took at least 1 s. Failures
  are never stored. The directory is 0700 and entries are 0600, written
  by the atomic publish path of files.form. Cache errors never change a
  verdict.

Why stat identity rather than a binary SHA-256: the Form SHA-256 device
is bit-sliced and costs about 19 s for the 4.8 MB host. It would erase
the benefit. A rebuilt or replaced binary has a new inode or ctime, and a
user cannot set ctime.

Trusted assumption (new): whoever can write `.form-cache/` in the working
directory can forge a success report for a closure, just as whoever can
write the binary or sources can change the verdict. Don't share a cache
directory with untrusted writers. Use a fresh directory for release or
publication checks. Those paths never read the cache anyway.

Tests: `scripts/test-form-cache.py [BINARY]` checks a hit (a planted
marker in the report is replayed), a copied binary, a touched binary, a
forged closure byte, truncated and garbage entries, a tampered import, an
edited root, that failures are not stored and that `--unverified` skips
the cache. Removing the identity comparison or the closure comparison
from compile.form makes the test fail (both mutants observed).

Observed: PrimeFetchA 1.72 s cold, 0.05 s warm.

## Verdict diff and totals (observed 2026-12-22, loaded 16-core host)

All 1521 `FormLang/*.form` files, 8 jobs, `--check` exit status, stdout
and stderr hashes compared against the previous host (f95c7080...):

| run                       | differences | summed wall |
|---------------------------|-------------|-------------|
| previous host             | baseline    | 4834 s      |
| new host, empty cache     | 0           | 4024 s      |
| new host, warm cache      | 0           | 1053 s      |

Warm cache: all 393 accepted files that took 1.5 s or more hit. BusSa5 went
from 422 s to 297 s cold and 0.6 s warm. Walls are noisy under machine
load. The pinned instruction counts above are the stable Q9 measurement.
The three-generation bootstrap gives seed == form2 == form3.
