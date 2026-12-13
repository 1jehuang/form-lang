# M4 native static control and guarded CFGs

## Contract

`FormLang/Backend/X64TsoControl.lean` proves a retirement-by-retirement
refinement from two immutable native CFGs to `Sys.Tso.Control` static-PC CFGs.
Any number of CPUs may independently execute either role. Every global step
selects one CPU and either retires one instruction or flushes one FIFO head.
No fairness, termination, loop-unrolling bound or SC observation premise is used.

| Role | Source static image | Native `XInstr` image |
| --- | --- | --- |
| Poll | load r0 from [r1]; branchZero r0 to 0; jump 2 | ld r0,[r1]; test r0; jz -2; jmp 0 |
| Writer | enqueue [r1] := r0; jump 0 | st [r1],r0; jmp -1 |

Offsets count native instructions, following `X64Proof.next`, not bytes.
The poll exit is an explicit self-loop, not a halting instruction.

## Actual PC and flags, not an atomic branch

The native CPU stores an `Int` PC and a saved ZF. Fetch reads the immutable
`XInstr` image at that PC with `X64Proof.fetchX`. TEST obtains its ZF from the
existing `X64Proof.exec1`; JZ and JMP obtain their PC from the existing
`X64Proof.next`. The sequential machine adapter supplies arbitrary irrelevant
memory and translation fields. These fields are not used for control retirement.

The simulation relation distinguishes these phases:

* Source PC 0, native PC 0: load pending.
* Source PC 1, native PC 1: TEST pending, old flags unrestricted.
* Source PC 1, native PC 2: JZ pending, ZF equals the saved register's zero test.
* Source PC 2, native PC 3: explicit exit self-jump.

TEST is one source stutter. JZ is a distinct source branch step. Competitor
stores and flushes may occur before or after either retirement. JZ tests the
saved load value even if shared memory has changed since TEST. Registers and
queues match exactly. Memory operations have the same modulo-64-bit data
rules as `X64TsoRefine.Retire`, witnessed by `load_tso` and `store_tso`.

## Theorems and assumptions

* `local_sim`: one actual retirement or FIFO flush is a source step or stutter.
* `step_sim`: the same result for any selected CPU, preserving all other CPUs.
* `trace_sim`: one coherent `TsoPrefix.Trace` of source steps/stutters and a
  pointwise `TsoPrefix.Aligned Related` witness for every native sample.
* `boolean_safe`: `Sys.Tso.Control.Inv` at entry implies every future numeric
  `Fits` condition, using `Control.run_invariant` through all runtime back edges.

The general theorem's `Safe` premise is only a numeric no-truncation condition:
all reachable reads from a CPU's current address and register r0 fit 64 bits.
It is not a simulation premise. `boolean_safe` discharges it from an initial
Boolean memory/register/queue invariant and Boolean source code. That initial
invariant is proved, not assumed, for the concrete two-CPU regression.
The regression checks a writer retirement and a separate writer flush between
TEST and JZ. Memory becomes one, but JZ correctly follows the saved zero value
back to PC 0. It also checks the nonzero exit and independent writer JMP.

## Fence placement on static source CFGs

`Sys.Tso.Control.Fence.place` analyzes possible pending stores on both arms
of each branch, including loops. It checks closure and falls back to marking
all PCs if analysis does not converge. Each source instruction gets a guard
slot and a relocated payload. Guards are MFENCE at flagged load sites and a
skip jump elsewhere. `place_safe` proves an empty local FIFO at every ordinary
load for initially empty queues. `trace` projects the transformed execution
to a coherent original TSO trace, retaining registers, memory, queues and
source PCs. Only guard retirements stutter. Flushes remain source events.
`refinement` also covers arbitrary finite endpoints. Neither proof claims
that all source outcomes remain possible, that placement is minimal, or that
the resulting native CFG has a verified byte-level implementation.
`scripts/check-m4.sh` runs the loop/join controls and transitive axiom audit.

## Composed guarded native CFGs

`TsoCfg.GuardTrace.compile_trace` projects every finite native trace of a
transformed Boolean-initialized control machine to one coherent original
trace. TEST, inserted guards and skip jumps are stutters. FIFO flushes remain
visible. `observations` preserves shared memory, CPU count, registers and
buffers at each sample. `load_drained` additionally requires empty initial
queues and proves an empty local FIFO at **every native ordinary load**,
including after branch joins and loop back edges. The proof rules out a
spurious load in the pending-JZ phase via the actual fetch semantics.

The regression in `scripts/X64GuardTrace.lean` checks a back edge and a flush
between TEST and JZ. This uses the direct cell/register model. No allocated
register, address rebasing, decoded-byte SC or general progress claim follows.
The older two-role proof below has a different scheduling contract.

## Guarded CFG bytes

`X64GuardBytes.lean` checks the full guarded encoding against supplied bytes,
rejecting unsupported-effect RET sentinels and operands outside the physical
register subset. `GuardTrace.decoded` covers every instruction boundary and
relative target. `GuardTrace.load_bytes` proves every represented ordinary
load has the indexed CPU's decoded MOV and a drained local FIFO under the
Boolean invariant and initially empty buffers. The regression rejects a
removed fence, a shifted jump, register 16 and unsupported subtraction.
Instruction fetch coherence, arbitrary byte entry, loader placement and
source register allocation are not part of this theorem.

## Allocated, GP-relative fixed pointers and interference

`X64GuardHomes` checks the backend's fixed register homes, including branch
operands. `X64TsoWords` allows 64-bit data. `X64GuardBase` restricts address
registers to stable pointer inputs and keeps them separate from data operands.
`X64GuardSetup` executes the checked register setup before concurrent scheduling:
`GP + 8*word` addresses must be aligned and the complete eight-byte cell must
fit. No dynamic address arithmetic, spills or memory translation is inferred.

`Base.footprint` proves that every native memory operand and every queued write
belongs to the set of initial pointer addresses. Every sample preserves all
other memory. `Base.noninterference` constructs a matching trace if initial
memory changes outside that set, preserving the entire CPU state, including
PCs, flags, registers and queues. `Base.interference` also allows outside
memory to change **between** native steps. A foreign step must leave every
CPU and every protected cell unchanged. Projecting outside memory back to its
initial values yields a coherent native trace up to stuttering. This does not
model a foreign CPU that can write a shared cell, timing or cache leakage.
These theorems require checked images, accepted setup, `Base.Ready` and empty
initial FIFOs. The regression changes address 4160 while a write to 4152 is
pending, then executes the flush. A change at 4152 fails the foreign-step rule.

## Fair two-CPU progress

`X64TsoProgress` uses exactly one polling reader with an empty FIFO and one
writer at its store PC. The writer publishes one to the same address every
time. Its initial FIFO can be empty or contain only those publications.
`Progress.Tick.native` projects each labelled event to a native `Step`.
`Fair` explicitly requires at least one writer retirement, an eventual flush
whenever the FIFO is nonempty and reader retirements on every suffix. It does
not assume that memory changes, that the branch exits or that the writer
stops issuing. `Progress.progress` proves permanent publication and exit
under those conditions. There is no bound on intervening events or time.

`five_polls` needs no fairness given a permanently published suffix and five
reader retirements in it. The regression's infinite fair schedule publishes
immediately after a stale load. TEST and JZ still take the old back edge.
Three more retirements are necessary and sufficient to reach the exit PC.
This witnesses sharpness of the five-retirement bound, not a hardware latency.

## Limitations of the two-role progress proof

This is a supported polling/writer instance, not a compiler correctness theorem
for arbitrary CFGs or arbitrary competitors. Competitors must match one of the
two supported roles. Source register indices and abstract memory locations are
identified with native GPR indices and native byte-cell addresses. There is no
`homeO` register allocation or `GP + 8*a` address rebasing claim here. The load
and store semantics are the abstract native TSO cell model, not an overlapping
byte memory model, instruction-fetch model, paging model or decoded executable.
No claim about alignment, hardware address validity, final linked bytes,
release/acquire SC reduction or progress for arbitrary competitors follows
from these theorems. A full M4 native/compiler closure remains
open outside this supported instance.

No new axioms or `sorry` are introduced. The four main theorem axiom audits
report only Lean's standard `propext`, `Classical.choice` and `Quot.sound`
(`boolean_safe` uses only `propext` and `Quot.sound`).

## Arbitrary shared updates

`X64GuardShared` drops the fixed-pointer assumption on the environment. When
every memory operand names a pinned register and no retirable instruction
writes one (`Pinned`, decided by `pinned`), `confined` shows every buffered
and issued address stays inside the initial pointer homes along any trace
whose foreign steps change arbitrary memory, including cells the native code
shares. `launch_confined` specialises this to a ready guarded launch and
`native_frame` keeps the register and buffer frame. The regression
`shared_cell` replays a foreign write landing between our store and its
flush, and a mutant overwriting the pointer home is rejected by `pinned` and
shown to queue an unpinned address. No value-level simulation is claimed for
shared cells.

## Reproduce

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Backend.X64TsoProgress FormLang.Backend.X64GuardFrame
python3 scripts/check-proof.py FormLang/Backend/X64Guard{Homes,Base,Setup,Frame}.lean scripts/X64GuardTrace.lean
python3 scripts/check-proof.py FormLang/Backend/X64GuardShared.lean scripts/X64GuardShared.lean
python3 scripts/check-proof.py FormLang/Backend/X64Tso{Control,Progress}.lean scripts/X64TsoControl.lean
```

The targeted build and both proof checks passed. Existing dependency warnings
are unrelated to this change. No new proof crossed the 500 ms advisory threshold.

## Guarded loads under foreign shared writes

`X64GuardEnv` interleaves guarded native traces with foreign steps that may
store any 64-bit value at any address, including cells the code loads, stores
or branches on. CPU state is unchanged by such a step. `GuardEnv.env_sim` maps
each native trace to a source trace in which foreign steps reappear as the
same memory updates, preserving `Related` at every sample. `load_drained`
proves an empty local FIFO at every native ordinary load. The underlying
`place_safe_env` holds because the may-pending analysis never consults memory
values. The regression writes `W64 - 1` to the loaded cell, executes the guard
and reaches the load with a drained FIFO. An unguarded store then load reaches
the load with a pending write. `GuardEnv.load_bytes` adds that the
supplied bytes decode to that load, and `homes_load_bytes` covers
register-allocated images certified by `Homes.Images`. The allocated regression
stores a full word into the loaded cell, retires the guard and decodes the MOV
from RSI into RAX with an empty FIFO. `GuardEnv.homes_trace` carries the whole trace back through guard erasure
and `homeO` allocation to one original source trace in which each foreign
step is the same memory update. `allocated_source` checks that the peer's word
is visible in the sampled source memory. No claim is
made about the values loaded, and foreign steps must not change CPU state, so this does not model the peer's own
FIFO or progress.

`X64GuardBaseEnv` lifts this through GP-relative pointer homes.
`Base.Env.checked_trace` takes a `Ready` fixed-pointer image and any native
trace interleaved with foreign writes to arbitrary physical memory. It yields
one source trace in which each foreign step is the GP view of the new memory,
and every native load decodes with a drained FIFO. The regression stores 42 at
physical 4152 (source word 7, addressed through RSI). The guard then retires,
the load is drained, and the source trace observes word 7 equal to 42.

## Dynamic GP-relative effective addresses

`X64TsoCfgGp` is a second static CFG compiler that uses the production
address lowering. Each source load or store becomes `lea T,[GP+8*a]` followed
by the MOV, so the address register may hold any runtime value, including one
produced by `add` or loaded from memory. `T` and `GP` are reserved, and
`clean` rejects any source operand naming them. LEA/MOV and TEST/JZ retire
separately, and `local_sim` matches a FIFO flush in any phase, including
between LEA and MOV. `Gp.compile_trace` maps every native trace, interleaved
with foreign 64-bit writes to any physical cell, to one source trace. Memory
is related through `view g`, FIFOs through `liftQ g`, and registers outside
`T`/`GP` exactly. Address fit (`GP + 8*a + 7 < 2^64`) and value bounds are the
explicit `Safe` obligation over all source traces. `safe_of_inv` discharges it
from an inductive invariant.

The regression computes address 6 with `add`, retires the LEA to byte 4144,
lets a peer store 99 there and then retires the load. Both the native RAX-home
and the source register observe 99. `Safe` is proved by an invariant over all
source interleavings with arbitrary bounded foreign writes. This compiler is
not yet composed with fence placement, `homeO` allocation or byte encoding,
and it does not model spills.

`X64TsoCfgGpFence` composes automatic fence placement with this lowering.
`Fenced.load_drained` shows that in every native trace of
`compileMachine g (transform s) m` with foreign writes, every `mov d,[T]` load
runs with an empty local FIFO. It assumes the source is clean, starts with
empty FIFOs, and satisfies `Safe` for the transformed program. The regression
checks that placement keeps programs clean, that it emits an MFENCE before a
store-then-load pair, and that the unfenced lowering has none.
`Fenced.load_bytes` adds byte admission (`Fenced.admit`): at every native load
in such a trace the admitted bytes decode to that MOV at its certified offset.
Index register 4 is refused by the encoder check rather than re-encoded.

`X64TsoCfgGpAlloc` puts fixed-home allocation (`homeO`) in front. Homes never
name `T` or `GP`, so allocated programs are admissible. `Alloc.compile_trace`
maps every native trace of `compileMachine g (transform (allocate s)) m` with
foreign writes to one trace of the original source `s`. `Alloc.observations`
relates memory through `view g`, FIFOs through `liftQ g`, and each homed source
register to its physical register. `Safe` is still stated for the allocated,
fenced program. The homed checker admits ADD (`lea d,[a+b]`). Spills are not covered.

`Alloc.safe_lift` derives `Safe` for the allocated, fenced program from `Safe`
on the original source. Fence slots are trivially fit, and each relocated
payload reads the same values through `homeO`. `Alloc.compile_trace_src` states
the end-to-end theorem with only source-level obligations. The `X64TsoCfgGp`
regression instantiates it, so its invariant-proved source `Safe` covers the
allocated native image under foreign writes.
