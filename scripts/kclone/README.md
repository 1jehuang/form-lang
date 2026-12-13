# Private process image clone

From the form-lang root run `scripts/kclone/run.sh`. Requires local Lean for
this checkout, already built `FormLang.Sys.KFork` and `FormLang.Backend.X64`
imports, Linux x86-64 with 4 KiB pages, GNU ld and cc. No Lake writes or fetches.
The runner checks KClone, lowers its compiled Sys ISA via X64.object, links
and executes it at a fixed test GP. It compares status and the whole window
against a widening C oracle, denies all window access during selected calls,
checks emitter overflow rejection and requires all eight ISA mutants to fail.

## Freestanding integration

For example, `scripts/kclone/run.sh scripts/kclone 268439552 16384` emits only
`scripts/kclone/form_kclone.o` for a 128 KiB window at virtual 0x10001000.
Arguments are an existing output directory (relative to repo root or absolute),
decimal byte GP and decimal capacity in 64-bit words. Link the ELF64 object
into the kernel and include `kclone.h`. No runtime, allocator or libc imports.
SysV AMD64: RDI child base, RSI parent base, RDX word count, RCX child limit,
R8 parent limit. RAX returns 1 on success or 0 on rejection. Normal SysV
callee saves, 48 bytes of save space below entry RSP, no red zone required.

All bases and exclusive limits are **word indices relative to GP**, not
pointers. Example: `form_kclone(8192, 0, used, 16384, 8192)` copies the first
`used` words of the lower half into the upper half. Either ordering works.
Each complete arena must fit the window and contain its requested prefix.
One arena must end at or before the other starts, even for zero words.
Malformed ranges, overlap (including slack), oversized counts and out-of-window
limits fail before any arena access. Only the child prefix changes on success.

Trusted kernel duties: derive bounds from authorized private allocations, map
canonical non-aliasing storage distinct from stack/code/metadata, keep mappings
stable and serialize the call against writers. Scrub unused child slack before
exposure. Publish the child and commit allocator/process metadata separately
after success. This is a word-image clone, not register capture, page-table
creation, pointer relocation, scheduling, or recovery from mapping faults.

`total`, `contract`, `parent`, `no_access` and `addresses` cover compiled Form
ISA execution and arithmetic bounds. `fork_agreement` compares a KFork record
split at hp, except for its cursor update. KFork itself uses unhomed registers
and an unchecked machine sum, so this entry reuses its underlying bulk loop,
not its allocator. Native bytes and ABI are regression-tested, not newly
proved end-to-end here.
