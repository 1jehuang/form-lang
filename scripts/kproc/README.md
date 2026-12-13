# Four-slot Form process table

Run `scripts/kproc/check.sh` from the repository root on x86-64 Linux with
the pinned Lean toolchain, cached KClone, KReady and Backend.X64 builds, and
a SysV C compiler. It builds KProcess in a private overlay, audits proof
dependencies, emits ELF objects and links a user-space test at GP 0x10000000.
Nothing boots. The oracle checks all 184 words after every call, including
slack, and rejects two intentionally faulty objects (missing copy store and
forced clone success). The test covers phase/token combinations, generation
exhaustion, malformed source limits, failed clone retries, interleaved slots,
private mutation, stale exits and repeated waits.

## Supervisor ABI

Slot `i` is a compile-time index 0 through 3, not an unchecked runtime offset.
The test symbols are `kp_<operation><i>` taking two uint64_t arguments and
returning one. Use the current generation as argument zero. Initially zero
words 80..95. Each record is `[ready, phase, generation, status]` at 80+4*i.
The trusted parent chooses a free slot. There is no implicit allocation.

* `stage`: free to staged, returning the incremented generation. At UINT64_MAX
  the slot cannot be reserved again. A failed reservation returns zero.
* `finish`: staged to live only after KClone copies all eight words from 128
  to 136+8*i. Argument one is the exclusive source limit in GP words. It must
  be at least 136 and at most the destination start. A clone rejection returns
  the slot to free without releasing its generation or changing its image.
  No child may access the image before publication. There is no tail to clear.
* `leave`: live to zombie, removes eligibility and saves argument one as status.
* `reap`: nonblocking wait for a zombie, delivers status in word 61, clears
  the saved status and frees the slot. Read 61 only after success, before any
  other successful wait. Finish, leave and reap return 1 on success, 0 otherwise.
  Phase or generation mismatch always returns 0 without changing memory.
* `ready`: slot query, ignores both arguments. Nonzero exactly for live slots.
  For KReady use N=4, D=16, a valid Kernel ring at 64..79 and CUR at 60.
  `dispatch` proves selection or idle using that scheduler. The native objects
  implement the lifecycle and eligibility queries, not the KReady scan.

## Boundary

Serialize whole calls against scheduling, interrupts, image writers and other
calls. The caller authenticates the parent and exiting child, protects metadata,
provides the source grant and supplies mapped, aligned, nonwrapping GP storage
through word 167. Generation is an identity check, not authorization. The
copied object is a fixed data image, not a CPU context, stack or page table.
The proofs concern Form ISA execution, including inline KClone code and exact
memory effects. History covers lifecycle calls with arbitrary register inputs.
No hardware atomicity, fault recovery, eventual scheduling or verified ELF
execution is claimed. The x64 backend, linker and ABI are exercised by tests.
