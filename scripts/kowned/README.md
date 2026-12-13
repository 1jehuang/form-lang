# KOwnedMap

Run `scripts/kowned/run.sh` from the project root on Linux x86-64 with 4 KiB
pages, the checkout's Lean, cc, GNU ld and local Tlb, ByteMem and Backend.X64
oleans. It checks KMap and KOwnedMap in a private overlay, prints proof
dependencies, emits eight ELF objects, links and runs them at GP 0x10000000.
The C oracle scans PTEs for aliases instead of consulting the reverse ledger.
It checks all 4096 arena bytes and status after each differential step. Separate
bounds tests deny access to the whole page. Selected state conflicts run with
read-only metadata, so even a redundant write fails.

## Contract

Trusted dispatch binds the calling process to `issueN` or `revokeN` for N in
0..3. Do not let callers choose entry points. SysV uint64 arguments are claimed
PID, virtual index (0..3), physical word and expected epoch. Return 1 on success,
0 on rejection. Processes 0/1 share pool [64,72), 2/3 share [72,80). Initialize
PTE words [8,24), reverse slots [32,48) and epochs [48,64) to zero. Keep these
words supervisor-private. Issue needs an empty slot and free frame. Revoke
checks both directions, clears both and advances the epoch. UINT64_MAX retires
the frame. Epochs reject stale requests, not guessing or impersonation.

`total`, `contract` and `guarded` cover the compiled Sys ISA and executed accesses.
`initial` and `Prefix.ownership` establish ownership and uniqueness after any
finite prefix of serialized completed calls. `stale` allows arbitrary intervening
calls after a successful revoke. There is no crash recovery or atomicity between
stores. Exclude all competing readers/writers during calls. The native objects
are tested, not proved through linking. These are software KMap tables, not
hardware x86 page tables. MFENCE orders memory, it does not invalidate TLBs.
Real reuse would require external invalidation, quiescence and data scrubbing.
