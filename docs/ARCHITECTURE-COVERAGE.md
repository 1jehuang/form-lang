# M5 and M6: architecture to binary

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

Use this inventory for the paired SERVICE image, not the allocator boot
fixture, mailbox pilot, [Form Kernel](RESIDENT.md) or a release decision.
For every proposed change, identify the observable contract, allowed worlds,
competitors, metrics and evidence for both safety and progress.

## Reproduce and inspect

From the root with the [Linux and QEMU prerequisites](SERVERLESS.md):

```bash
set -e
lake build FormLang FormLang.Architecture.Dispatch FormLang.Backend.X64DispatchPlans
for test in Interleave ArchitectureProgress BootProgress BootExecution BootNativeExecution; do
  lake env lean "scripts/$test.lean"
done
lake env lean --run scripts/Synthesis.lean
scripts/formboot/test.sh
scripts/check-boot-refinement.sh
scripts/check-service-proofs.sh .lake/serverless/paired.elf
./form --check FormLang/KPagesInventory.form
./form --check FormLang/KPagesKA3.form   # likewise KA4..KA8
nm -g --defined-only .lake/serverless/{paired.elf,form.so}
nm -n .lake/serverless/paired.elf
```

`check-boot-refinement.sh` rebuilds the pair with `scripts/serverless.sh`.
The latter assembles `boot.S` with `SERVICE=1`, links via `kernel.ld` and
converts to `paired.elf`. Only invoke and reset go into the host `form.so`.
Pass the ELF explicitly to `check-service-proofs.sh`: omitting it checks
symbolic and embedded witnesses only. That proof gate does not boot a VM.

## Register and audit a procedure

Specify initialization, enabled actions, allowed steps and cost, safety and
its inductive proofs in `Architecture.Spec`. Supply a projection and construct
[`Certified`](../FormLang/Architecture/Core.lean) for the **exact** family of
statement witnesses (`A → Stmt`), not a generator or a second executable.
`Implements.total` gives a completed Form ISA run from every safe enabled
input. `refines` covers every such completion. `trace` composes enabled calls
from initialization. `Example.rejected` rules out a same-cost wrong increment.
`Snapshot.implementation` requires the root to differ from the reserved word.
Neither example registers a binary entry.

For the pair, update [PairedProcedures](../FormLang/Architecture/PairedProcedures.lean)
including its [leaf contract](../FormLang/Architecture/KernelLeaf.lean),
`requires`, `ensures`, ABI and expected bytes. Keep roles
exhaustive and offsets distinct. `PairedImage.accept` checks `KBootPages.accept`,
`BootPair.check`, generated blocks and explicit assembly/data slices.
`PairedImage.registered` proves each role's source contract and exact linked
bytes. It does **not** prove every call reaches them with the right state.

| Form symbol | File offset, not VA | Statement witness and contract |
|---|---|---|
| `form_dispatch` | `0x1640` | `BootDispatch.dispatch`: separated current and peer slots, ordered writes, exact price |
| `form_invoke` | `0x19050` | `KGuest.guest`: byte input, guest result and memory frame, custom two-register result tail |
| `form_reset` | `0x1cb0` | [Form reset_contract](FORM-MATH.md#reset-a-range-of-words) and `KScrub.scrub`: exact cleared range, frame and cost |
| `kadmission_{0,1}_0_dispatch` | `0x1690`, `0x19a0` | `KAdmission.transition`: valid ledger, exact success or refusal, preservation of other rows |
| `kadmission_{0,1}_0_finish` | `0x18000`, `0x18620` | Same family, finish |
| `kadmission_{0,1}_0_reserve` | `0x18310`, `0x18930` | Same family, reserve including stale epoch checks |

The [paired build](../scripts/serverless/objects.py) links boot assembly with
nine objects produced by `./form` from [three shared leaves](../scripts/kernel/objects.py)
and [one accounting template](../scripts/kadmission/transition.form.in).
Only slot zero is linked for each tenant, with the arena in argument three.
`Dispatch.lean` and the two `emit.lean` drivers supply full ELF references,
never fallback objects. Separately, the [ISA check](../scripts/kernel_artifacts.py)
requires all 519 emitted rows to implement the nine statement witnesses.
Neither test alone verifies the linker or the x86 calling context.

`scripts/kpages/inventory.py` checks global and weak symbols, sizes, file
offsets and RX mappings against the Form registry
`FormLang/KPagesInventory.form` (offsets and all nine sizes proved by
`--check`: three there, the six kadmission sizes in `KPagesKA3..8.form`
from the generic encoder length theorem `ImgLen.il_enc_len`; `--eval`
remains a cross-check) plus fixed
`_start`, `stackA/B` and `dataA/B`. It rejects added, removed and renamed
exports using GNU tools. Inspect local assembly too: boot, long-mode entry,
trap stubs, interrupt/resume, `start_service`, `end_service`, `user_entry`,
`bad_input` and `trace` are not registered Form leaves. Console targets such as
`putc`, `done`, `failed` and `finish` can have data symbols.

`form_carve`, `form_scrub`, ownership and process harness exports are separate.
`scripts/check-kernel-compiler.sh` checks `KernelCompiler.Handler` for `kcall2`
on immutable Form words, requiring the compiler, parse and layout premises.
Release still needs every reachable path, including indirect, inlined and
stripped code, tied to the exact final artifact, assumptions and audited roots.

## Native SERVICE lifecycle

`ServiceKernel.certified` supports up to 65,536 logical lanes. Owners are
one-based, lane indices zero-based, with disjoint seven-word rows. `history`
composes enabled compiled calls in shared memory with ABI registers supplied
at boundaries. Keep dispatcher writes and scrub ranges outside protected rows.
The dispatcher still chooses between **two** supplied slots.

For a staged, authorized live job, `total` and `retire` cover reserve,
accounting dispatch, guest, reset and finish in order. The result matches the
interpreter, all 256 arena words clear, quota is released and epoch advances.
`no_replay` rejects the old epoch without modifying memory. `metered` bounds
accounting by 54 Form instructions per call including rejection. The five
bodies cost at most `19*length + 1459`, excluding staging, ABI setup, scheduling,
interrupts and I/O. A reservation is not a timing measurement. `staged` uses
fresh logical states, not a shared physical boot. `boot_schedule` takes IRQ
histories and budgets. `reporting` takes frames.

For the **fixed** pair, [ServicePlatformOnline.execute](../FormLang/Architecture/ServicePlatformOnline.lean)
starts with exact shipped bytes and patches both requests. Its projection
connects loaded entry, startup, four user returns, synchronous yields and paid
exits, account updates, reset scans, stale reserve refusals, both UART rows
and DONE to the first debug OUT. Require ready mode, 782 DMA schedule entries
and at least 119 readiness hits in the poll prefix. The cost is `28529 + 3*reads`
projected instructions, not elapsed time. See the [platform assumptions](SERVICE-PLATFORM.md)
and [execution and observer proofs](SERVICE-PROOFS.md). This does not cover
arbitrary tenants, interrupted failures, physical fetch or asynchronous IRQs.

## Trace a dispatcher failure

1. **Call and stop.** RDI/RSI/RDX/RCX hold current and peer word indices,
   opaque resume token (zero retires) and result index. Save the token, then
   write the nonzero peer token or fall back to resume. Ordered updates matter
   if the result aliases a slot. `BootPair` uses a separate result. `BootExecution`
   supplies arguments without changing memory and follows the actual result.
   `BootNativeExecution.call_agrees` relates native body memory to that evaluator,
   not scratch registers. `drive` starts from live slots, translation permissions,
   external keep decisions and fuel. The second retirement ends the prefix.
   Zero means both slots are empty. No retired job returns. Exhausting fuel
   alone does not imply completion. The regression follows A, B, A, A and
   rejects a fifth call after zero.
2. **Entry and wrapper.** Body entry needs R15 zero and permitted low identity
   hits, dirty for stores. `BootWrapped.Calls.refines` adds six pushes, GP setup
   and six pops to RET. Require stack and argument separation, DF clear and
   slot preservation between calls, not unchanged unrelated memory. `BootImageEntry.histories`
   constructs a cold supervisor witness with five write translations, not proof
   startup performs them. `BootCallSite.execute` checks the slice at file
   `0x1310`, shifted arguments, CALL to VA `0x100640`, reload, TEST and JZ.
3. **Delivery.** `BootTSS` projects successful installation and RSP0 readback.
   `BootIDT` selects 32, 128 and 129. Ring-3 software INT 32 is rejected.
   `BootGate` normalizes the frame with aligned user RSP. `BootInterrupt`
   saves 15 registers and checks CS, stack, CR3 and continuation. Require a
   positive timer budget before decrement. The generic `Hook` assumes frame,
   slots, translation and register preservation. Byte pins alone do not prove
   the hook, EOI, faulting pushes or descriptor behavior.
4. **Restore.** `BootRestore` checks POPs, metadata skip and IRETQ at
   `[0x135c,0x1383)`, assuming successful segment loads. `Interval.retained`
   preserves the 20 consumed words across specified calls, resets, other-job
   saves, register changes and disjoint writes. `BootGuestReturn` and
   `BootPeerPause` cover live registers, CF/ZF and linked guest PCs, not the
   standalone sentinel RET. [Resumed memory](M2-CACHE.md#literal-bytes-and-resumption)
   and eventual rescheduling are separate.

## Progress and races

`Concurrent.Observer.progress` requires compatible enabled steps, local
`leadsTo` and visible events on **every suffix**. Hidden calls preserve the
view but may cost time. Remaining enabled forever does not prevent starvation.
`Interleave.serialize` uses two PCs sharing all registers and memory under SC.
Each right-then-left pair must commute preserving state, PCs and both costs.
Both calls must finish. `search_iff` covers bad **final** states within a
combined retirement budget. `L L R L R R` is a shortest lost update for the
compiled increments, not evidence about deadlock, transient faults or native
[TSO](M4-RUST-ATOMICS.md).

`BootProgress.Execution.tight_wait` attains the one-dispatch lower bound for
two live jobs and one selection per dispatch **if the next dispatch occurs**.
With initial entry permissions, continuing timer/yield budgets T/Y and at
least `T+Y+2` fuel, `paired_lifecycle` proves termination within that many
calls. `History.exact_cost` counts `8*n+b` native body instructions for `n`
calls with `b` live-peer cases, not wrappers, delivery or service latency.

## Compare designs

1. Give every `Synthesis.Family` member the same spec and view, with exact
   action prices (`Family.compiled`). `mix` chooses per action at generation.
   Require `EnabledWorkload` after every allowed outcome.
2. `Grammar.solve` recombines observed choices independently on the workload,
   using a fallback elsewhere. Seeds are additional candidates, so restrict
   them too. It cannot invent primitives. Prune only by strict dominance of
   a componentwise lower bound by an allowed seed. `solve_exact` preserves
   exhaustive winner membership including ties, not ordering or multiplicity.
3. `solve_compiled` supplies a safe run at the summed price. `mem_frontier`
   compares instructions, loads, stores, branches and flushes in a finite pool.
   Claim family-wide optimality only with coverage or an attained lower bound.
   Lookup assumes a prepared table. The two-record tick/peek `Dispatch` example
   is not the boot scheduler. `fair_ticks` requires consecutive dispatches.

`BootDispatch.unique` selects forwarding over reload in both peer cases:

| Plan | Form instructions, empty/live | Loads | x64 bytes | Wrapped instructions before RET, empty/live |
|---|---:|---:|---:|---:|
| Reload | 5/6 | 2 | 87 | 23/24 |
| Forward | 4/5 | 1 | 73 | 21/22 |

Both use two stores, one/two branches and no flush. `Dispatch.Low.native_dominates`
uses the same low-VA state and SysV wrapper, excluding RET and caller.
Only forwarding is linked. Like the [allocator comparison](M2-CACHE.md#allocator-and-traps),
this compares two implementations of one policy, not architectures, cycles
or a [production release](RUNTIME-RELEASE.md).
