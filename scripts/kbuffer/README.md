# KBuffer acceptance

From the form-lang root on Linux x86-64 with 4 KiB pages, Python 3.9+, `cc`,
the pinned Lean toolchain and local build artifacts for `FormLang.Sys.ByteMem`
and `FormLang.Backend.X64`:

```sh
python3 scripts/kbuffer/check.py
```

The check rebuilds KBuffer in a temporary Lean package overlay, emits SysV
objects with `Backend.X64.object`, links and invokes them against an anonymous
mapping. It tests inaccessible payload and end pages, all byte offsets, peer
sentinels, hostile 64-bit inputs, maximum representable refunds and retries.
Controls widen the check, drop a credit store, or dispatch the wrong job.

This is a standalone kernel entry, not a trap installer. Trusted code selects
which job's function to enter and supplies the arena at object generation.
Never expose the other entry points, GP, account words or scratch to guests.
Use `fn(op, offset, value)` with read=0 or write=1. A positive return encodes
byte + 1. Zero means disabled or rejected. The positive reserved balance is
also the enable flag. On error it moves to free credit once. The caller owns
initialization, serialization, nonwrapping address and account provisioning,
and scrubbing before reuse. The proofs cover Sys and compiled Form ISA, not
native encoding, faults, speculative execution, timing or concurrent calls.
