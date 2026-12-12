# M2: allocator execution at the boot fixture's low user addresses

`FormLang/Backend/X64CarveLow.lean` closes the selected allocator-body data-execution gap left by the high-direct-map `Sys.KCarve.carve_sysv` theorem. It uses `XSteps` and the existing `exec1`, so loads and stores really call `X86.step` and `X86.xlate`. It does not assume an external `SRun` for the desired execution.

## Exact selected layout

The baseline `scripts/formboot/boot.S`, `fixture.inc`, and `kernel.ld` image was assembled and linked with the actual emitted allocator and dispatcher objects. `nm kernel` confirmed:

| Job | User data VA | Physical data | CR3/root | PT |
| --- | --- | --- | --- | --- |
| A | `0x201000` | `0x107000` | `0x103000` | `0x106000` |
| B | `0x202000` | `0x111000` | `0x10d000` | `0x110000` |

These are the baseline allocator fixture placements, not a claim about SERVICE images or arbitrary future linker layouts. `invoke` passes the four consecutive word indices in RDI, RSI, RCX and R8, the byte request in RDX, and the wrapper sets R15 to zero. Native execution here starts immediately after that wrapper prologue, at CPL3.

The four metadata words are cursor, remaining, result and success. The three requests are A: 24, 41, 40 from capacity 64 and B: 16, 81, 80 from capacity 96. Stage 0 fits, stage 1 rejects after that fit, and stage 2 consumes the exact remainder. Metadata stages are linked by `successive_memory`, rather than treating them as unrelated initial memories.

## Proof outputs

* `lowers` and `native_program` identify the literal 30-instruction body with the actual compiler lowering and `Sys.KCarve.program`. The whole-object encoder/decoder certificate remains `Sys/KCarveX64.lean`.
* `run_sound` proves the bounded executable witness implies the existing relational `XSteps`, including the exact retired-instruction count. Computational proofs use proof-producing `cbv` or `decide +kernel`, not a trusted native evaluator.
* `translates` proves all four low metadata addresses admit both reads and writes, translate to their **different** physical addresses, and leave paging memory unchanged on these hits. CPL is 3. The single selected cached leaf has U, W, D and NX set, with PKRU zero.
* `execute` proves all six actual fixture paths reach body PC 30. Fitting paths retire 26 body instructions, rejection 13. The proof is universally quantified over background physical memory.
* `memory_effect` gives the exact ordered physical updates. Fitting writes result, cursor, remaining, success. Rejection writes only success zero. `frame` preserves every other physical memory cell, including paging structures. There is no data-cache or PSC framing claim.
* `view` reindexes the metadata slots to 0..3 while keeping cursor values and request/count values unchanged. `sys_memory` establishes the existing `Sys.KCarve.Success` or `Failure` predicate, not an independently weakened specification. `bounds` proves `Fits64` and identifies the branch using the actual request and remaining count. `execute_contract` packages the native trace and that same memory contract into one execution witness.
* `warm_reachable` constructs the selected U/W/D/NX translation from empty TLB and PSC using an ordinary user-mode machine store through a four-level root. It is a concrete cache reachability witness, not an assumption that firmware initialized D.

## Important paging representation boundary

`X86.walkL` and `X86.pre` index paging cells at `base + idx`; GNU assembly places PTE quadwords at `base + 8*idx`. Consequently `cold` explicitly uses the model-indexed projection: PD slot 1 is at `PD+1`, and the private PT leaf is at `PT+1` for A or `PT+2` for B. Root and physical frame addresses, entry values and permissions are unchanged. Data loads/stores still use the actual byte VAs and PAs.

This is the same normalized table-word convention used by `Architecture.BootCacheLive.imageMem`. It is **not** a byte-for-byte loader refinement. The index-zero supervisor cold witness in `X64DispatchLow.lean` does not expose this distinction, but the allocator's PD1/PT1/PT2 accesses do.

## Deliberate scope

This is selected, sequential **body** execution. It does not add a low-VA SysV wrapper/stack proof, instruction-fetch translation, interrupts, interleavings, an ELF loader proof, or general cache preservation. Entry supplies the selected cached dirty leaf; `warm_reachable` independently shows that leaf is obtainable in the normalized walk model. It does not prove that the unmodified boot startup performs the warmup store, or compose the warmup and the six bodies into one full boot trace. `successive_memory` connects metadata, not complete register/cache states across calls.

No new axioms or proof escapes are declared. The audit reports only Lean's standard `propext`, `Quot.sound` and, for arithmetic/logic proofs, `Classical.choice` dependencies. There is no `sorryAx` or `Lean.ofReduceBool` dependency.

## Reproduce

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Backend.X64CarveLow
lake env lean scripts/CarveLow.lean
```

The audit checks all six complete metadata transcripts, the physical frame, and theorem axiom dependencies. Validation also ran the existing real-object `scripts/formboot/qemu.sh` integration driver: fit, rejection, exact fit, ring-3 isolation and fault retirement all passed (`FORM BOOT PASS`). A scratch-file mutation changing the native `jz` offset from 5 to 6 is rejected by Lean, including the exact lowering identity.
