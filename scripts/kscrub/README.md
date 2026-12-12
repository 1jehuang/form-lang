# Invocation-private word reset

From the form-lang root on Linux x86-64 (Lean via elan, Bash, GNU binutils,
coreutils, cc and Python 3):

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Sys.KScrub FormLang.Backend.X64
scripts/kscrub.sh
lake env lean --run scripts/kscrub/emit.lean form_scrub.o 0
```

Import `FormLang.Sys.KScrub` directly. Call `FormLang.Sys.KScrub.scrub`
with r0 = first **word index** b and r1 = **word count** n. Proofs use
`gen scrub` with default scratch allocation. `scrub_spec` and `scrub_isa`
give termination, the complete memory equation and preservation of registers
outside r16..r19. `result`, `full_clear` and `isolation` apply to any completed
Eval. For all natural n including zero the exact Form ISA cost is 5+5n
instructions, no loads, n stores, 1+2n branches, no flushes.

`reuse` compares equal ranges with equal memory outside and arbitrary private
contents. It gives equal costs and equal entire output memories. Any subsequent
Sys program with *common freshly supplied registers* has identical Eval outcomes.
This is not register sanitization. Other data, including earlier copies of
secrets, must be managed separately.

Link the emitted object into the caller as SysV
`void form_scrub(uint64_t b, uint64_t n)`. The final emitter argument is a
decimal GP baked into the wrapper (r15), not a third function argument. Each
store starts at GP + 8*(b+i), 0 <= i < n. For GP zero use an aligned byte
pointer divided by eight. Require 64-bit arguments, a representable b+n,
and a mapped, writable, aligned, exclusively owned ordinary RAM range with
no address wrap, aliases to protected data, or overlap with code or the live
stack. No runtime validation, fault recovery, synchronization or atomicity.
The SysV wrapper also uses stack storage, outside the Form data-memory model.

`scrub_x64` in the emitter checks the complete backend instruction list for
all 64-bit GP values. The test pins the 100 text bytes at GP 0 and 4096 and
executes the linked symbol against a full-buffer oracle with negative controls.
These are finite native checks, not a proof of hardware, ELF loading or native
execution cost. No claim about elapsed time, concurrent observers, caches,
speculation, physical remanence or crash persistence. No scheduler or allocator
hook is installed. Invoke after quiescing the previous owner and before reuse.
