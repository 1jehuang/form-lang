# Clear invocation-private words

From the checkout on Linux x86-64 with project Lean/Lake, Bash, GNU coreutils and
binutils, cc and Python 3:

```sh
scripts/kscrub.sh
lake env lean --run scripts/kscrub/emit.lean form_scrub.o 0
```

The test builds dependencies, checks the 100-byte text for GP 0 and 4096 and compares
native results to a full-buffer oracle. The emitter bakes a decimal byte GP into R15.
Call SysV `void form_scrub(uint64_t b, uint64_t n)` with a **word index** and
**word count**, not pointers. Writes start at `GP + 8*(b+i)` for `0 ≤ i < n`. At GP zero
divide the aligned byte address by eight.

Quiesce the owner before reuse. Require representable `b+n`, nonwrapping addresses,
aligned, mapped, exclusively writable ordinary RAM, no aliases to protected data, code
or live stack, and a valid SysV stack for six saves. No runtime validation, fault
recovery, synchronization or atomicity.

[KScrub](../../FormLang/Sys/KScrub.lean) uses r0/r1 for `b/n`. `scrub_isa` clears
exactly that range, preserving registers outside r16..19. Form ISA: `5+5n` instructions,
`n` stores, `1+2n` branches, no loads or flushes. `reuse` needs equal memory elsewhere
and fresh common registers for subsequent calls. This does not erase registers, other
copies, caches or persistent traces.

## Native and paired checks

```sh
scripts/kreset/check.sh
# With .lake/serverless/paired.elf from scripts/serverless.sh:
scripts/kresetlow/check.sh
python3 scripts/kreset/linked.py
```

* [X64Scrub](../../FormLang/Backend/X64Scrub.lean) models a disjoint high direct-map
  window, not Linux pointers. Core cost `11n+6`, wrapped `11n+19` before RET. Store `k`
  (zero-based) follows `11k+7` core steps. Guard-page tests cover 0..1024 words. The
  linked check verifies placement, call targets and bytes, including mutations.
* [Low reset](../../FormLang/Backend/X64ResetLow.lean) assumes admitted CR3, supervisor
  entry, correct TCB-derived arguments, frame and warm translations for both private
  pages and the save page. Through final POP, 11,283 steps clear 8192 bytes, preserve
  peer, tables, return word, DF and callee saves. Six scratch slots can retain values.
  [Both orders](../../FormLang/Backend/X64RetirePair.lean) cost 22,566 before returns,
  excluding intervening work. Already retired bytes must stay clear. Quota handoff
  relates memory outside scratch to serialized finish, not live accounting execution.
  These slice proofs do not establish entry, cold translations, instruction fetch, RET
  transfer or interrupt behavior.
