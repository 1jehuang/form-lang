# Original five priorities: acceptance record

Updated December 12, 2026. **The original five priorities are not all finished.**
A development gate and a scoped proof are evidence, not a replacement for the
original milestone requirements in `MILESTONES.md`.

## Reproduced checkpoint

Commit `ace95b1ae575c57138f269622e605ab550965201` passed the expanded
`scripts/check-five-priorities.sh` in a detached worktree with unchanged start
and end source snapshots. Build, M5, M6, M4, M2 and M1 gates all exited zero.
The report is retained locally as `five-priorities.J3Di8OAD` under the scratch
root. External framekernel, toolchain and emulator dependencies remain explicit.

In a detached worktree, set `FRAMEKERNEL` to the absolute path of the
framekernel checkout. The default `../rust-kernel` is relative to the worktree.
The subsequent `cd0db31` stack-certificate change passed `lake build FormLang`,
`scripts/CallBound.lean`, the bootstrap audit and `scripts/bootstrap.sh --check-reference`
separately. It is not part of the pinned five-gate run.

The gate now also checks finite native dispatcher histories, native polling
TEST/Jcc interleavings, fresh paired-image admission and mutations, normalized
live-cache misses/fills/root switches, low-user allocator paths, trap byte
slices, Sys compiler source generation and actual RV64 trailing-input rejection.
The guarded compiler reproduces itself in 26,240 Form-image bytes, matching
its native-seed output and the Lean reference. This is not native ELF
self-reproduction. The exact compiler SHA-256 is in `bootstrap/compiler.sha256`.

## Original acceptance still required

| Priority | Closed seams in this iteration | Remaining original acceptance |
| --- | --- | --- |
| M5 | SC two-PC mover serialization, stuttering progress and shortest compiled races. Native body histories from initial hits, exact second-retirement stop and no resurrection | Derive native entry, ABI, interrupt, initialization and interference premises from the whole deployed execution, including wrappers and terminal histories; enforce complete release coverage |
| M6 | Certified component grammar discovery, safe pruning, workload costs, selected production dispatcher and allocator object-byte checks | Independently reviewed and approved real release profile; exact deployed whole bytes with prefix memory safety, setup/boundary costs, faithful reference and competitor scope. No profile is approved merely by this gate |
| M4 | Minimal scan-passing load-guard insertion for fixed threads, coherent native-prefix observations, immutable static-PC source loops, separately retired native TEST/Jcc polling roles | General allocated native CFG/byte lowering and optimized Rust atomic mappings, fair implementation progress, full hardware-model correspondence. Retain Loom/Shuttle |
| M2 | Separate real four-level boot roots and preemption tests; live normalized table/PSC/TLB proofs and literal byte walk with accessed-bit updates; low-user native allocator paths; encoded trap-envelope and linked byte-slice checks | Literal byte-addressed loader/CPU/cache refinement, compiled boot/trap/context procedures instead of handwritten assembly, full native isolation/cost composition, general scheduler/flush policy and real block/virtio/DMA driver integration |
| M1 | Actual Sys frontend/codegen in the canonical production compiler; accepted-input output-length proof and fixed point; fetched prefix agreement including arbitrary trailing tokens after a valid statement, dispatcher stack transfer, empty output and stale-cursor guards | Total arbitrary-byte parser agreement/rejection, general bounded-call stack discipline, verified I/O/native execution chain and native compiler ELF reproduction without Lean generation |

The cache proofs explicitly distinguish normalized table-word addresses
`base + index` from literal byte table cells `base + 8*index`. The user data
translation proofs also require evaluated addresses below the model's direct-map
boundary. Neither assumption can be silently erased when claiming full native
kernel isolation.

Detailed contracts and executable commands are in `M1-ACCEPTANCE.md`,
`M4-ACCEPTANCE.md`, `M4-PREFIX.md`, `M4-NATIVE-CONTROL.md`,
`M5-ACCEPTANCE.md`, `M5-NATIVE-EXECUTION.md`, `M2-CACHE-WALK.md`,
`M2-CARVE-LOW.md`, `M2-TRAP-LOWERING.md`, and `RUNTIME-RELEASE.md`.
