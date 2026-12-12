# KAdmission on x86-64

From the form-lang root on Linux x86-64 (Lean/Lake, Bash, cc, Python 3):

```sh
bash scripts/kadmission/check.sh
```

This builds `FormLang.Sys.KAdmissionX64`, runs `lake env lean --run scripts/kadmission.lean`
(Sys decisions, exact 3/0 store counts and selected memory checks), emits 18 ELF
objects, requires tenant 65536 to fail emission, links without libc and calls
the actual code via ctypes. The independent Python oracle checks the return
word and compares all 720960 words plus two sentinels after every call. It
uses two live allocations and tenants 0, 12345 and 65535, both slots and all
operations. Expect 72 accepts and 456 rejects. Controls cover wrong identity,
phase, stale/future epoch, replay, zero amount, mismatched charge, overbooking,
peer above capacity, a would-wrap sum and retirement. The Sys tests also cover
out-of-word Nats that cannot be passed through the native ABI.

## Freestanding supervisor hook (not installed by the test)

```sh
lake build FormLang.Sys.KAdmissionX64
mkdir -p .lake/kadmission
lake env lean --run scripts/kadmission/emit.lean .lake/kadmission 0 12345
```

Link the desired `.o` files into supervisor `.text` (RX, no executable stack).
Each is a self-contained SysV leaf named `kadmission_T_B_OP` where `T` is a
decimal tenant, `B` is 0 or 1 and `OP` is reserve, dispatch or finish. Example:

```c
#include <stdint.h>
extern uint64_t kadmission_12345_0_reserve(uint64_t epoch, uint64_t amount,
                                          uint64_t *word_zero);
```

* Use a supervisor stack (16-byte aligned before call, space for return PC,
  six saved registers and any interrupt frames). RDI/RSI are epoch/amount,
  RDX is a trusted aligned **byte pointer to word zero**, not a row pointer.
  The wrapper saves RBX/RBP/R12-R15 and sets R15 from RDX. All word accesses
  use `R15 + 8*index`. RAX is exactly 1 for success, 0 for rejection. Treat
  caller-saved registers and flags as clobbered. Scrub before guest return.
* Reserve a private, nonaliasing, fault-free, nonwrapping mapping of at least
  720960 uint64_t words (5767680 bytes). Keep it disjoint from stack, code,
  guest mappings, allocator pools and any conflicting metadata. Word 60 is
  `Kernel.CUR`, holding the **word index** `64 + 4*T`, not an address or ID.
  The 65536 four-word records start at 64. Admission rows start at 262208:
  `262208 + 7*T` holds immutable capacity, then two `(phase, epoch, charge)`
  triples starting at offsets 1 and 4. Provision capacities and zero triples
  once before use. Do not reset epochs or recycle identities on live state.
* Serialize the entire call with scheduling, CUR changes and all readers and
  writers across CPUs/interrupts. Establish CUR from trusted scheduler state.
  Select a linked entry via a checked supervisor table, never a guest pointer.
  Reserve with current epoch and positive amount. Only dispatch on a queued
  slot and launch work only if dispatch returns 1. Finish after completion.
  Repeat the same epoch and amount for both. Finish increments epoch and frees
  the charge. A free slot at UINT64_MAX stays retired. Rejection leaves memory
  unchanged. The three stores are not transactional or crash-safe.

## Evidence boundary

`transition_spec` proves total exact `Allowed`/`commit` or unchanged rejection
for the very Sys program passed to `compile`. `machine_safe` proves the ISA
result, isolation and preservation given `Valid`. `transition_homed` checks
all compiled operands for every specialization against backend homes without
using r2. `arena_bounds` bounds both triples. Saturating subtraction lowers
via unsigned borrow and conditional move. The quota check never adds charges.
`Allowed.bounds` protects the only potentially incrementing addition. The
ELF emitter uses `lowerA` and `encodeAll` with a runtime-base wrapper, not a
second implementation. Native tests are evidence, not a proof of that wrapper,
linker, hardware, absence of transient stores or supervisor integration. No
concurrency, global capacity, physical metering or guest execution guarantee.
