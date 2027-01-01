# GPU kernels in Form

Compose a `GpuKernel` in ordinary Form and check it with the same compiler
as the rest of your library. `--kind opencl` writes **OpenCL C 3.0 source**,
not a host loop, a CPU emulator or a vendor-specific binary. No GPU, Python
or C compiler is needed to emit it. Checking and dispatch are separate.

```sh
./form --check --kind opencl FormLang/GpuExample.form
./form --kind opencl FormLang/GpuExample.form group.cl
./form --kind opencl FormLang/GpuTickets.form tickets.cl
```

Use fresh output names. A successful build can replace a file. Add
`--reference old.cl` to require exact equality with a previously reviewed
artifact. Rejection leaves the destination intact. Plain `--check` checks
a declaration library. Include `--kind opencl` to also require the GPU
entry point, pinned backend, safety witness and literal artifact replay.
There is no `--unverified` exception.

## First kernel

Put this in a sibling of `Gpu.form`, for example `FormLang/GroupSum.form`.
Keep `import Gpu` first. Other sibling imports may follow it. The constants,
functions and proofs are normal Form declarations, so you can parameterize
and reuse sections of a kernel.

```text
import Gpu

def kernel : GpuKernel := gpuKernel wg64
  (gpuSet g0 gpuInput
  (gpuSet g1 (gpuReduce workgroup gpuSum g0)
  (gpuOut g1)))

theorem kernel_safe : GpuSafe kernel := decide
```

Each group of 64 work-items reads 64 adjacent unsigned words. Every lane
receives the **same** sum modulo 2^32 and writes it to its own output word.
There is one dispatch, not one launch per operation or group. This is not
[CPU-controlled four-lane SIMD](FORM-COMPILER.md#integer-simd).

[GpuExample.form](../FormLang/GpuExample.form) additionally swaps adjacent
words through a tile and gathers the value 33 lanes ahead, modulo the group
width. Try deleting `gpuBarrier`: the proof fails before publication.
[GpuTickets.form](../FormLang/GpuTickets.form) uses two atomics to get one
group-local and one device-wide ticket. Each result packs the group ticket
in the low six bits and the device ticket in the upper 26. Require the
initial device counter plus the lane count to be at most `2^26` so every
returned device ticket fits. Assignment to lanes is nondeterministic.

## Operations

The public constructors are in [GpuCore.form](../FormLang/GpuCore.form).
`gpuKernel width code` selects `wg1`, `wg2`, `wg4`, `wg8`, `wg16`, `wg32`,
`wg64`, `wg128` or `wg256`. A `GpuCode` is a finite sequence of operations
ending in exactly one `gpuOut`. Each nonterminal takes the remaining code
`k` as its last argument. `d`, `p`, `x`, `y` and `i` denote initially zero,
lane-private `uint` registers `g0` through `g15`. Destinations may alias
operands. There are no raw pointer, string, early-exit or branch constructors.

| Statement | Device effect per lane |
| --- | --- |
| `gpuSet d expr k` | Evaluate one expression and write `d` before `k`. |
| `gpuPut tileA x k` | Write `x` into this lane's slot of a workgroup tile. |
| `gpuGet d tileA i k` | Read the published slot `i % width` into `d`. |
| `gpuBarrier k` | All lanes meet at a workgroup barrier with a local-memory fence. |
| `gpuShuffle d x i k` | Read `x` from workgroup lane `i % width`, even across subgroups. Separate scratch, with a barrier before reading and another before reuse. |
| `gpuStore cell order x k` | Store a word atomically. |
| `gpuOut x` | Write `x` at the global ID and finish. |

| Expression | Result |
| --- | --- |
| `gpuLane`, `gpuWidth`, `gpuGroup`, `gpuGroups`, `gpuGlobal` | Local ID, local width, group ID, group count and global ID in dimension zero. |
| `gpuSubLane`, `gpuSubWidth`, `gpuSubGroup`, `gpuSubGroups` | Subgroup local ID, **actual** size, subgroup ID and number of subgroups in this workgroup. |
| `gpuInput` | Read `src[global_id]`. No writable alias of `src`. |
| `gpuU32 hF hF hF hF hF hF hF hF` | 8 hexadecimal digits, most significant first. `gpuByte h2 h1` is 33. `gpuOne` is 1. |
| `gpuBin op x y` | `gpuAdd`, `gpuSub`, `gpuMul` wrap. `gpuAnd`, `gpuOr`, `gpuXor` are bitwise. `gpuShl`, `gpuShr` use the low five bits. `gpuEq`, `gpuLt` return 0 or 1. |
| `gpuSelect p x y` | Value `x` if `p` is nonzero, else `y`. Not conditional execution of an effect. |
| `gpuReduce team op x` | Reduce `gpuSum`, `gpuMin` or `gpuMax` across `workgroup` or `subgroup`. Broadcast the result to that team. |
| `gpuSubShuffle x i` | Read `x` from subgroup lane `i % gpuSubWidth`. Never infer that ID from the workgroup lane. |
| `gpuLoad cell order` | Atomic read. |
| `gpuFetchAdd cell order x`, `gpuExchange cell order x` | Atomic addition or exchange. Return the old value. |
| `gpuCas cell order x y` | Strong compare-exchange from `x` to `y`. Returns the observed old value, with relaxed failure order. |

### Sharing and ordering

`tileA` and `tileB` each have `width` slots. They are separate and start
uninitialized in every group. The compiler tracks them independently:

1. A `gpuPut` gives every lane exclusive write access to its own slot.
   Repeated writes are allowed. A new write invalidates previous publication.
2. `gpuBarrier` publishes a written tile. It does not initialize a fresh tile.
3. Arbitrary reads are now allowed. After any such read, **another barrier
   is required before overwriting the tile**. Otherwise a writer could race
   a slower reader. It is fine to end the kernel without reusing the tile.

Only the explicit barrier advances these phases. Neither a subgroup operation
nor an implementation detail of a reduction or shuffle grants access. There
is no grid-wide barrier or guarantee that two workgroups run concurrently.

An atomic cell couples its address space and synchronization scope:
`groupCell` is one local word per workgroup (initialized once to zero by
lane zero, then fenced, only if used). `deviceCell` is a caller-initialized
global word shared by all groups. No mixing of atomic and non-atomic access
is possible through these constructors. Loads accept `readRelaxed` or
`acquire`, stores `writeRelaxed` or `release`, and read-modify-write
operations `relaxed`, `rmwAcquire`, `rmwRelease` or `acqRel`. Acquire does
not force a load to observe a particular release. A workgroup barrier is
not a cross-group publication protocol.

## Running the output

The host or driver builds `group.cl` with `-cl-std=CL3.0`, supplies buffers,
enqueues `form_gpu` once, then waits for completion before consuming the
results. Intermediate values stay on device. Buffers can stay allocated
between launches. This target does not run the program, manage tenant
access or choose a device. **The caller must enforce**:

* The OpenCL C 3.0 execution and memory model, with the optional features
  actually used. In particular check workgroup collective functions,
  subgroups, `cl_khr_subgroup_shuffle` for subgroup shuffles and the relevant
  order/scope capabilities for atomics. An OpenCL 3.0 version string alone
  is insufficient. No assumption of warp lockstep or a fixed subgroup size.
* One dimension, zero global offset, `1 <= N <= 2^32-1` lanes. Full groups
  of the required width, dividing `N`. Check kernel-specific workgroup and
  local-memory limits, addressable byte lengths and allocation limits.
* Three disjoint, aligned buffer arguments in order: at least `N` readable
  `uint`s, at least `N` writable `uint`s, and one read-write `atomic_uint`.
  Use a compatible 32-bit representation and device byte order. Complete
  input placement and atomic initialization **before** the launch. No
  concurrent host modification, aliasing dispatch or premature readback.

## Proof boundary

The program and its static witness are checked in Form, not inferred from
profiling. [GpuPhases](../FormLang/GpuPhases.form) proves by induction on
`GpuCode` that admission implies a legal two-tile transition trace for all
starting states. [GpuLaws](../FormLang/GpuLaws.form) checks cell, ordering,
initialization and collective spellings. [Gpu](../FormLang/Gpu.form)
checks the per-instruction byte grammar, including both shuffle fences,
and ties the trace and framing to the actual [emitter](../FormLang/GpuEmit.form).
The [terminals](../FormLang/GpuTokens.form) are closed ASCII byte writers.
There is no raw OpenCL escape.

The [host](../bootstrap/compile.form) pins the normalized transitive `Gpu`
declaration prefix from the same in-memory import snapshot. It binds
`kernel` and `kernel_safe` to `gpuCompile`, `GpuSpec` and `gpu_sound` itself.
The [checked byte path](FORM-HOST.md#checked-byte-filters) first proposes a
result with the empty argument, then rechecks the actual literal buffer and
its proof in a fresh checker. The 65,536-byte output ceiling, normal proof
budgets and axiom restrictions apply. Neither a user filter nor a cached
`--check` verdict can substitute for this step. There are no new axioms.

This proves admission and byte correspondence in the stated grammar, **not**
that the kernel computes a particular application result, the correctness of
the OpenCL specification, driver compilation, hardware execution, absence of
all races in a foreign caller, a hardware cycle bound or a runtime release
certificate. The byte terminals' interpretation as OpenCL, host binary,
checker, resolver, pin comparison, buffer handling and OS remain trusted.

## Reproduce

```sh
python3 -B scripts/gpu/check.py
# Physical lab only, using the shared Just Rust render lock:
~/.local/bin/uv run --offline --no-build --no-config --python 3.12 --script scripts/gpu/arc.py
```

The first command has no device dependency. It checks the six complete
artifacts and uses Clang's SPIR64 parser if present. It tests wrong types,
phases, evidence, flag combinations, changed dependencies and a corrupted
byte proposal. For an intentional backend change, `python3 -B scripts/gpu/registry.py`
prints the normalized length, digest and packed hook for review against
`bootstrap/compile.form`. It never changes a pin. Rebuild the host and
review the new kernel bytes before changing lab digests.

The physical gate needs a private absolute `JCODE_SCRATCH_DIR`, offline
pinned Python packages, Linux namespaces, `bwrap`, the Intel ICD and the
existing `~/justrust-clean-room/experiments/gpu/run` lock. Busy exits 75.
Only fixed, hash-checked shaders enter the render jail. Expected values are
checked after it exits. No CPU reference is part of dispatch.

**Observed 2027-01-01 UTC**, Intel Arc B390, driver 26.40.40196, warnings
as errors: all six passed, including output and atomic guard words. Group
sum/gather, paired tickets and subgroup shuffle each ran 5 × 64 lanes.
Each subgroup fixture group reported two subgroups of 32. Atomic ordering
and CAS observations used one lane, tile reuse and consecutive shuffles
3 × 256, unsigned extrema and shift masking 4 × 2. The one-lane case checks
returned values, not synchronization between lanes. These observations
are neither throughput measurements nor a result for a different vendor.
