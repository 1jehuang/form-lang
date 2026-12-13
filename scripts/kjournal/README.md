# KJournal: one KStore word per durable transaction

From the form-lang root on Linux x86-64, with the pinned local Lean toolchain,
`.lake/build/lib/lean` artifacts for `FormLang.Sys.KStore` and
`FormLang.Backend.X64`, Python 3.9+ and `cc`:

```sh
LEAN_PATH=.lake/build/lib/lean lean -DwarningAsError=true FormLang/Sys/KJournal.lean
python3 scripts/kjournal/check.py
```

The second command rebuilds KJournal in a disposable overlay, reports proof
dependencies, emits ELF objects and phase lists from Lean, links the objects,
and runs them on a synthetic temporary file. Nothing is installed.

## Protocol and trust boundary

GP addresses 16,387 initialized, aligned 64-bit words, without wrap or alias
with code or stack. Words 0..16383 are the KStore arena. The last three words
are private journal scratch: absolute destination, replacement and valid flag.
Start with a durable zero flag. Other scratch can be stale and is not scrubbed.
Serialize all access including readers. Do not accept external log images:
replay trusts a nonzero flag to imply a valid, authorized log record.

Trusted dispatch first authorizes a KStore write. **Instead of** issuing the
volatile write to home, supply its absolute word (owner × 64 + offset) and
value in r0/r1 (SysV RDI/RSI) to the five phase calls in order. These are
internal calls, not a checked public syscall. Persist after **each** call:

1. `address`: write destination to scratch.
2. `data`: write replacement to scratch.
3. `publish`: set flag to 1. Once durable, recovery must install the new value.
4. `replay`: if flagged, copy logged value to logged destination.
5. `clear`: set flag to 0. Finish persistence before reuse or reporting completion.

On restart run `replay`, persist, then `clear`, persist (args zero). If a
barrier fails, do not advance or acknowledge. Recovery requires storage to
have settled first. The `Cut` contract allows the current store to be lost,
fully present or, except for the atomic marker, arbitrarily torn within that
word. Earlier persisted effects survive, with no collateral corruption,
late writes, or later phases crossing barriers. No liveness assumption beyond
eventual successful recovery for observing the result.

## Evidence

`executes`, `contract` and `calls_iff` connect the phases to compiled Form ISA
steps. `compiled_prefix` covers every list take length. `old_or_new` also
covers torn writes, comparing the entire home projection. `retry` preserves
the logical image and readiness across another recovery cut, so it can be
reapplied. `committed` and `completed` rule out loss after publication and on
completion. `kstore_recovery` compares against an accepted KStore execution
from the same pre-state, not a second physical write.

The runner uses a shared file mapping, flush plus fsync per native phase,
separate forked workers for prefixes and restarts, and pread comparisons.
It checks all six transaction boundaries, all three recovery boundaries,
injected tears, stale scratch, edge destinations and full-width data. It also
compares a native KStore write and requires detection of dropped replay,
misdirected replay, early clear and publication without the payload.
Process exits retain the OS page cache. This tests code and recovery images,
not power failure, marker atomicity, or a filesystem's persistence guarantees.
The Lean proofs do not verify x64 lowering, the host driver or storage media.
