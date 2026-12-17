# M2 and M3: boot, memory isolation and kernel leaves

Run from the checkout root with the [Linux build tools](COMPLETION.md#reproduce-the-development-gates),
including both QEMU targets. These checks need no sibling kernel. Use the
[paired SERVICE](ARCHITECTURE-COVERAGE.md) and allocator fixtures only for
development. They share `scripts/formboot/boot.S` but not the same image.

```bash
scripts/form-kernel.sh
scripts/formboot/test.sh
scripts/check-boot-refinement.sh
```

- `form-kernel.sh` checks RV64, compiler-produced handler bytes, the host
  allocator and x64 boot. `formboot/test.sh` exercises ring-3 isolation,
  fault retirement and PIT preemption, matching full transcripts. Controls
  include a missing EOI, late retirement, exposed peer page, shared stack,
  damaged save and changed dispatcher or allocator text.
- `check-boot-refinement.sh` rebuilds `.lake/serverless/paired.elf`, checks
  exports and image mutations, runs translation and native regressions on
  those bytes, then checks the separate allocator and trap slices. For a
  focused rerun after that build use
  `lake env lean --run scripts/BootCacheData.lean .lake/serverless/paired.elf`,
  `lake env lean scripts/CarveLow.lean` or
  `lake env lean --run scripts/X64Trap.lean "$(mktemp -d)"`.

## Check translations before claiming isolation

A checked page walk says nothing about old cache entries. At `0x204000`,
`BootCache.stale_hit` lets A hit B's stack through a stale global user entry
even after flushing MOV CR3. `stale_not_walk` rules this out for the image's
walk. The example starts with arbitrary caches, not caches produced by boot.

Use [BootCacheWalk.Ready](../FormLang/Architecture/BootCacheWalk.lean) for
CPL3 **data** accesses below `KBASE`. `Ready.initial` constructs cold caches
for an accepted image. Otherwise establish all three invariants:

1. `BootCacheLive.Live`: CR3 selects the checked job root. Both tenants'
   table words match the image except accessed/dirty (A/D) bits. Use
   `SameMem`, not `X86.ADonly`: a change from 7 to `0x112027` can set A while
   replacing the frame. Translation preserves the other bits even on faults.
2. `PscSound`: each active paging-structure cache (PSC) entry matches its
   root prefix for **every** VA sharing the key, including accumulated W/U/NX.
   `pscSound_translate_fill` preserves this across old-memory fills and A/D
   updates. `xmiss_walk` derives a checked walk even on a cached-prefix start
   or clean-entry write rewalk.
3. `BootCache.Safe`: no global user entries, including hidden ones. Active
   PCID user entries reach read-only shared text or that tenant's data/stack.
   This ensures frame confinement, not exact virtual slot correspondence.
   `xmiss_safe` covers fills. INVLPG and INVPCID preserve safety. Type 2
   INVPCID establishes it from arbitrary entries. `Ready.switch` requires
   the incoming checked `jobCR3` with no-flush clear, even for shared PCID 0.

`BootCacheData.Ready.mixed` and `mixed_peer` preserve readiness and exact
peer-private bytes through finite mixed X86 loads/stores, faults included.
`LowTrace` bounds each **evaluated** address, because loads can change later
addresses. Private writes cannot alias tables. CPL3 high stores fault, but
supervisor direct-map stores can overwrite peer bytes (`high_store_bypass`).

### Literal bytes and resumption

Do not equate normalized X86 cells at `base+i` with literal PTEs at
`base+8*i`. The private-page probe fails under that substitution.
`InterpretsTables` relates just the cells. `BootByteWalk.segment_realizes`
projects the ELF segment. `translate_agrees` relates little-endian walks,
permissions, faults, read counts, TLB and A/D writes.
[BootByteWalk.image_peer](../FormLang/Architecture/BootByteData.lean)
and `scheduled` protect the other tenant during each checked slice of
one-byte requests, not the active tenant against itself. PSC fills still
use the normalized view. Requests are not decoded CPU instructions.

[BootResumeMemory.round_spec](../FormLang/Architecture/BootResumeMemory.lean)
adds PKRU read permission for key zero and **no** global data-page entry.
Flush to the peer, allow any low trace, flush back and explicitly translate a
data read. `Rounds.safe` gives a usable hit and unchanged private bytes for
either returning tenant. `after_switch_return` needs a valid guest entry,
live frame and completed tail. This is a refill policy, not proof that boot
performs the warmup. Loader and fetch fidelity, speculative effects, multi-byte
atomicity, arbitrary switches, DMA and continuous execution remain separate.

## Allocator and traps

`BootCarve.unique` selects guarded over eager. `Sys.KCarve.carve_sysv` takes
RDI/RSI/RDX/RCX/R8 = cursor index, remaining index, byte request, result index
and flag index. Require distinct metadata words, `Fits64`, a valid stack,
matching homes and a disjoint direct-map window. A fit writes old cursor,
advances cursor, reduces remaining and sets success. A miss clears only the
flag. Form costs are 11/6 instructions, x64 bodies 26/13, with wrapper 39/26
before RET. These are steps, not cycles. `check-carve.py` checks executable
placement, bytes and boundaries in both `kernel` and `boot.elf`.

The fixture instead uses low VAs. `Carve.Low.execute_contract` starts after
the prologue with a dirty permitted TLB hit. A requests 24, 41, 40 from 64
and B requests 16, 81, 80 from 96. `successive_memory` links fit, refusal and
exact fit for metadata only. `warm_reachable` constructs the hit separately
via a normalized four-level store. No low-VA wrapper or interrupted run follows.

[X64Trap](../FormLang/Backend/X64Trap.lean) uses Intel SDM 325462 rev. 084
Vol. 2 for canonical SWAPGS, PUSH/POP except RSP, IRETQ and SYSRETQ.
`irq_bytes_roundtrip` requires a total `KBody`, CPL3, canonical RIP and
sufficient stack slots. Boot uses handwritten assembly, not that GS-swapping
template. The object and linked tests compare the 15 saves, reverse restores,
metadata skip and IRETQ and reject register-order and RET substitutions.
They do not verify the whole handler. The model uses natural registers and
8-byte slots, omits full descriptor and fault behavior and does not lower
GS-relative syscall accesses. Boot CS/SS `0x23/0x1b` differ from syscall
`0x33/0x2b`. Verify CR3, TSS, context and body execution separately.

## Framekernel handoff

M3.1 reconciled Form `dda272a9` and Framekernel `6c12d5d7` against the
latter's `docs/FORM-CODEV.md`. The inspected HAL had two opt-in substitutions,
not default replacements. Recheck pins and features on **both** revisions.
The kernel's Lean dependency need not match the object producer. On Linux
x86-64 with cc, GNU binutils and Lake, build and compare the bundle:

```bash
set -eu
K=$(realpath "${FRAMEKERNEL:-$HOME/rust-kernel}")
O=$(realpath "$(mktemp -d)")
git rev-parse HEAD
git -C "$K" rev-parse HEAD
grep '^rev' "$K/proofs/lean/lakefile.toml"
bash scripts/x64-obj.sh "$O"
cmp "$O/form_frame_abi.rs" "$K/crates/hal/form_frame_abi.rs"
for leaf in form_bulk_copy form_frame_zero; do
  hash=$(sha256sum "$O/$leaf.o" | cut -d' ' -f1)
  grep -A1 "\"$leaf.o\"" "$K/crates/hal/build.rs" | grep -F "$hash"
done
```

To inspect an existing EFI read-only, record its digest and require one
nonempty copy of each leaf in `.text`. This checks drift, not execution:

```bash
EFI="$K/target/x86_64-unknown-uefi/release/boot-uefi.efi"
sha256sum "$EFI"
objcopy -O binary -j .text "$EFI" "$O/image"
for leaf in form_bulk_copy form_frame_zero; do
  objcopy -O binary -j .text "$O/$leaf.o" "$O/$leaf"
  python3 -c 'import pathlib, sys
image, code = (pathlib.Path(p).read_bytes() for p in sys.argv[1:])
if not code or image.count(code) != 1: sys.exit(1)' "$O/image" "$O/$leaf"
done
```

For a fresh build, point `K` at a separate trusted kernel build checkout of
the same revision with its toolchain, QEMU and OVMF. In the same shell, run
these writable checks and require `LEAF_LINKED = true` in the host test.

```bash
(
  cd "${K:?}" || exit 1
  export RK_FORM_LEAF_DIR="$O" FEATURES=hal/form-leaf RELEASE=1
  rustup run stable cargo test -p hal --features form-leaf form_leaf -- --nocapture
  scripts/run-qemu.sh
  python3 scripts/verify-form-leaf.py --objects "$O"
  scripts/run-qemu-smp4-entry.sh
  scripts/run-qemu-rustc-smp4.sh
  bash scripts/verify-form-reuse.sh
  bash scripts/verify-lean-link.sh
)
```

- **G1 to G4, G10, G16, G17:** use `extern "sysv64"` even on UEFI, not
  Microsoft x64. At base zero pass aligned addresses divided by eight.
  Copy takes RDI destination, RSI source and RDX word count. Require disjoint
  ranges, stable source ownership and the source lock, not `memmove`. Zero
  takes only RDI for 512 words. HAL uses Rust for other zero lengths.
  `ByteMem.lower_sim` requires fitting stores. `bulkCopy8_x64` and
  `frameZero8_x64` reach RET in `14*n+7` and `5639` body steps under `Win`.
  `wrapper_sysv` separately covers stack and saved registers. Still prove
  pointer provenance, nonwrapping nonfaulting mappings outside the stack,
  Verus `external_body` correspondence and ELF/COFF conversion through callers.
- **G5/G18, G6, G7/G14, G9, G25:** `X86Pte` models local invalidation, not
  concurrent A/D or reuse. `uc_x64_contract` covers handwritten quadword user
  reads with `__ex_table` fixup and remaining count. Host SIGSEGV tests reject
  missing and wrong landings, not a proof of byte tails, faulting stores or
  page walks. `X86Ctl`, `X86PortMmio` and `X86DeviceObserver` are models.
  Descriptor writes and AP shadow comparisons do not replace drivers or scheduling.

Keep Rust, Miri and Kani until differential, boot, SMP, snapshot and cost gates
pass. Update `docs/hal-cost-manifest.txt` in Framekernel from proved counts,
calibrate VM and metal profiles and measure check waits. The userspace
`pilot/x86` is separate. For G8/G21, run the experiments explicitly:

```bash
lake build FormLang.Experiments.{TsoTicket,TsoWriteback,SharedSnapshot}
```

Snapshot root costs exclude payload construction and recursive reclamation.
