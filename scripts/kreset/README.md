# KScrub execution checks

Run `scripts/kreset/check.sh` from form-lang on Linux x86-64 with 4 KiB pages,
Lean/Lake, a C compiler and GNU timeout. It builds `FormLang.Backend.X64Scrub`,
checks ten theorems transitively against Lean's standard `propext`, `Quot.sound`
and `Classical.choice` allowlist, and proves a concrete dirty two-page example.
It then runs the existing serverless emitter and links its `reset.o` directly.
The native test checks the entire allocation, repeated with different contents,
for all counts 0 through 1024 at left, middle and right offsets. Inaccessible
pages flank the allocation. Short, long and shifted calls test the oracle.

Import `FormLang.Backend.X64Scrub` and open `FormLang.Backend.X64.Scrub`.

* `safe_run` constructs `SRun` for `compile (gen KScrub.scrub)` without taking
  trace safety as input. `simulate_prefix` applies `sim` to arbitrary ISA
  prefixes. `execute` uses `compile_correct` to reach the core RET in `11*n+6`
  retired instructions under `Rel` and `Arena`.
* `x86_prefix`, `access` and `at_ret` also cover stops inside lowerings. At
  each store, exactly `k` words have been erased, the next store is zero to
  `GP+8*(p+k)` with `k<n`, and `11*k+7` instructions have retired. No core
  data loads. All other physical memory cells are unchanged.
* `wrapped` and `native_1024` use `wrapper_correct` on the GP-zero `fnCode`.
  Counts include saves and restores but exclude RET: `11*n+19`, or 11283 for
  the two-page `end_service` reset. Saved registers, RSP, DF and return address
  are preserved. The wrapper may write save slots outside the data window.

`Arena` requires `p+n` representable and every accessed word in `Win` (64-bit
kernel direct map, disjoint from the protected frame). `Entry` supplies RDI=p,
RSI=n, word bounds and a direct-map stack with space for six saves. The model
is sequential. Its high direct-map condition is not a claim that Linux host
pointers or low boot addresses satisfy `Win`. Native tests are separate evidence,
not a proof of encoding, loading, paging or hardware. Native calls require a
valid SysV stack and aligned, writable, exclusively owned ordinary RAM without
wrap or overlap with live code or stack. No concurrency or timing claim.
