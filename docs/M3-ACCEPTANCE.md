# M3.1 acceptance: Framekernel HAL substitution inventory

**Two opt-in frame substitutions, zero default replacements.** This reconciles
[M3](MILESTONES.md) with Framekernel `docs/FORM-CODEV.md` (G numbers below).
The Linux `pilot/x86` experiment is separate from the kernel integration.
This inventory does not approve migration or retire Rust checks.

Source snapshots inspected on 2026-12-13: Form `dda272a9`, kernel `6c12d5d7`.
Both worktrees were active. The kernel's `proofs/lean/lakefile.toml` pins Form
`673e36768336a47b8ce0d0e8b8cd9280a02cfc70`, **not** the local Form HEAD.
The HAL build checks generated artifacts separately from that Lean dependency.

## What actually runs

In `crates/hal/src/mm.rs` on x86-64 UEFI or `target_os = "none"`, enabling
`hal/form-leaf` routes admitted frames through `form_leaf.rs`. With the feature
off the kernel uses Rust. `crates/hal/build.rs` checks `form_frame_abi.rs` and
both ELF SHA-256 pins before setting `form_leaf_linked`. A mismatched bundle
must fail the build. UEFI uses `objcopy -O pe-x86-64` and a static archive.
The declarations must remain `extern "sysv64"`, not UEFI's Microsoft x64
`extern "C"`. Base zero means arguments are aligned addresses divided by 8.

| Path | Contract and coverage |
| --- | --- |
| G4/G10 `mm::copy_frame` → `copy_frame_words` → `form_bulk_copy` | RDI destination index, RSI source index, RDX word count `n`. Copy the initial source words to the destination, leaving other data unchanged. Disjoint ranges within both slices, not `memmove`. The HAL uses 512 words, rejects aliasing and holds the shared-reference lock for a live source. |
| G4/G10 `mm::zero_frame` → `zero_frame_words` → `form_frame_zero` | RDI destination index only. Zero exactly 512 words (4096 bytes), leaving other data unchanged. `zero_words` uses Rust for any other length. |
| G5/G18 PTE | `Sys/X86Pte.lean` models local updates and invalidation. Kernel `paging::store_pte` calls Rust `pte_leaf::pte_set_noflush`, not a linked Form replacement. Concurrent A/D updates, reuse and cross-CPU invalidation need separate justification. |
| G6 user copy | `Backend/X64UserCopy.lean` proves `uc_x64_contract` for a handwritten quadword read loop with fixup and remaining count. Host object only. The test excludes faulting stores, byte tails, real page walks and kernel recovery. |
| G7/G14 devices | `Sys/X86PortMmio.lean` and `Sys/X86DeviceObserver.lean` model device behavior and visibility. The host descriptor write test does not substitute for port, MMIO or DMA code. |
| G25 AP handback | `crates/hal/src/form_handback.rs` compares a six-word SysV result with Rust when linked. A shadow assertion and probe are not a scheduler replacement. |

## Proof boundary and observations

* **Model proofs (G1/G2).** `FormLang/Backend/X64Sys.lean` gives
  `bulkCopy8_x64` and `frameZero8_x64` assuming successful lowering, related
  byte/word/machine states and `Win` for all accesses. The modeled bodies take
  `14*n + 7` and `5639` steps respectively to reach `ret`, not cycles or
  whole-call costs. `X64Abi.lean` theorem
  `X64.wrapper_sysv` separately covers the modeled return, stack and saved
  registers under its entry, safe-run and memory hypotheses. `X64Enc.lean`
  checks encoding against the Form decoder, not the CPU or linker.
* **Open correspondence (G3/G16/G17).** Generated declarations and Verus
  `word_index`/`indexed_byte` arithmetic do not derive the handwritten
  `external_body` specs from Lean. The pinned `FormFrameBridge.same_bytes`
  compares scrub models, not the FFI. Still require a checked contract link,
  pointer provenance, ownership, stable nonfaulting mappings, nonwrapping
  aligned spans in the model window outside the stack frame, and evidence
  connecting the decoder, conversion, link and UEFI call sites to that model.
* **Observed here.** Using the existing `.lake/build/bin/x64obj` (no fresh
  Lean build), the generated declarations matched and both ELF hashes matched
  `build.rs`. The `scripts/x64-obj.sh` host checks passed 20,000 copies,
  2,000 zeros, 20,000 descriptor writes and 4,000 user reads (1,828 faulting).
  The missing-table and wrong-landing mutants exited 3 and 1 as required.
  The existing release EFI `.text` contained each frame routine exactly once
  (116 and 117 bytes respectively). EFI SHA-256:
  `d765af34a74931d21f0094b059afb3b55a4e74478b96a58d101d8d38536d45c4`.
  That identifies an artifact, not its source revision or executed paths.
* **Reported, not rerun.** Kernel `docs/FORM-CODEV.md` records feature boot,
  SMP4 entry and rustc SMP4 on earlier inputs, and a restored-worker pilot
  with four rejected ABI/object mutations at `43836c08`. Neither a snapshot
  model nor those runs prove current production snapshot cost or Nitro behavior.
  `docs/hal-cost-manifest.txt` still exempts copy and counts zero once.
  M3.2–M3.5 remain separate: prove correspondence and deployed leaves, rerun
  integration and hardware calibration, then measure Miri/Kani counts and wait
  time before and after any retirement. No speedup inferred here.

## Reproduce

From Form on Linux x86-64 with Lean, binutils and a C compiler. This rebuilds
rather than relying on the existing emitter. Only reads the sibling tree.

```bash
set -eu
K=${FRAMEKERNEL:-$HOME/rust-kernel}
O=$(mktemp -d)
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

For the read-only image check, use the same shell and an existing release EFI:

```bash
EFI="$K/target/x86_64-unknown-uefi/release/boot-uefi.efi"
sha256sum "$EFI"
objcopy -O binary -j .text "$EFI" "$O/image"
for leaf in form_bulk_copy form_frame_zero; do
  objcopy -O binary -j .text "$O/$leaf.o" "$O/$leaf"
  python3 -c 'import pathlib,sys
image, code = (pathlib.Path(p).read_bytes() for p in sys.argv[1:])
print(len(code), image.count(code))
if not code or image.count(code) != 1: sys.exit(1)' "$O/image" "$O/$leaf"
done
```

For fresh kernel gates use a **separate trusted build checkout** with the
kernel toolchain, QEMU and OVMF. These commands write build outputs. Pass the
absolute bundle path from above. Require `LEAF_LINKED = true` in the host test.

```bash
export RK_FORM_LEAF_DIR="$O" FEATURES=hal/form-leaf RELEASE=1
rustup run stable cargo test -p hal --features form-leaf form_leaf -- --nocapture
scripts/run-qemu.sh
python3 scripts/verify-form-leaf.py --objects "$RK_FORM_LEAF_DIR"
scripts/run-qemu-smp4-entry.sh
scripts/run-qemu-rustc-smp4.sh
bash scripts/verify-form-reuse.sh
bash scripts/verify-lean-link.sh
```
