# M2: live boot-image words survive A/D writes and PSC fills

`FormLang/Architecture/BootCacheLive.lean` closes a preservation part of the
boundary in `M2-CACHE.md`. It does **not** close the complete miss-to-image-walk
or TLB-fill isolation proof.

The follow-up `BootCacheWalk.lean`, documented in `M2-CACHE-WALK.md`, now
discharges those two obligations in the normalized table-word model. The
literal byte-loader interpretation boundary remains explicit.

## Concrete gap

`X86.ADonly m n` says each new word is unchanged **or has an A/D bit set**.
It does not require the frame, U/S, RW, PS, G, PK or NX bits to stay fixed.
For example replacing the constant word 7 with `0x112027` satisfies ADonly
but changes the frame. The regression proves that example and rejects it
under the stronger relation used here.

`SameMem n m` uses the existing `X86.Ni.Same` relation pointwise: bits above
bit 6 and below bit 5 are identical. `walkL_same`, `xmiss_same` and
`xlate_same` prove this stronger preservation for the existing X86 functions,
not a parallel interpreter. Their quantifiers include arbitrary starting
levels, caches, virtual addresses, successful/faulting walks, large leaves,
and read/write translations. This is a non-A/D-bit preservation theorem,
not a monotonicity claim about which A/D bits get set.

## Live connection to the boot image

`Live b t s` records three distinct obligations:

1. `KBootPages.accept b`, checking both tenant tables and both job CR3 words.
2. Every one of the 4096 table entries of the two tenants agrees modulo A/D
   with its **actual image entry**, not just an independently invented layout.
3. The active X86 root is the selected tenant's checked physical root.

`live_of_job` connects CR3 to the image's `jobCR3`. `live_expected` then derives
agreement with the layout from the actual certificate. `live_translate` and
`live_load` preserve the relation, including permission and not-present faults.
`loads_preserve` carries the live relation and PSC soundness through any finite
sequence of actual X86 load instructions with arbitrary register indices.

`imageMem` supplies a concrete table-word projection of the ELF bytes and
`initial_live` supplies a non-vacuous initialization theorem for every accepted
image. It follows the model's existing address convention, table base plus
**entry index**, rather than table base plus eight times the index. This is
not a proved refinement of the real ELF loader's byte writes. The initial
state explicitly chooses empty caches. Certificate acceptance alone says
nothing about old caches, and a caller may instead supply `Tables` directly.

## PSC fill safety proved

`PscSound s` requires every active PSC entry to equal the root prefix,
including accumulated W/U/NX permissions, for **every** address in its key
region. It does not just validate the address that created the entry.

* `idx_of_key` and `pre_key` prove that prefix decoding depends only on the
  PSC key. These are general arithmetic/inductive proofs, not finite probes.
* `pre_same` shows root-prefix decoding is unchanged by any A/D-only update
  under the strong relation.
* `pscSound_fill` proves existing `X86.fillPsc` preserves soundness, including
  old entries retained when the candidate prefix faults.
* `pscSound_translate_fill` checks the subtle ordering in `X86.step`: PSC
  entries filled from the old memory remain valid in the translated memory.
* `pscSound_load` proves this for actual successful and faulting loads.

Soundness constrains only active slots at levels 0 through 2 because those
are the slots `start` reads. Other PCIDs are not claimed sound after a switch.

## Checks

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Architecture.BootCacheLive
python3 scripts/check-proof.py FormLang/Architecture/BootCacheLive.lean scripts/BootCacheLive.lean
lake env lean --run scripts/BootCacheLive.lean .lake/serverless/paired.elf
```

The script audits the central theorem dependencies against only `propext`,
`Classical.choice`, and `Quot.sound`. No new axiom or `sorry` is introduced.
Its executable part reads the actual paired ELF, checks acceptance, and probes
both roots: a four-load cold read, zero-walk warm read, one-load clean-write
PSC rewalk, A/D preservation across all 4096 table entries, zero-walk dirty
write, a guard fault, and a write-to-shared-text fault. Runtime probes are
regressions, not substitutes for the universal preservation theorems.

## Remaining M2 boundary

Still open here: deriving a successful `walkFrom` leaf's `KBootPages.Walk`
from `Live` and `PscSound`, including composing a cached prefix with the
A-updated suffix. Consequently universal TLB-fill confinement and preservation
of `BootCache.Safe` are **not** proved by this module. The executable probes
exercise TLB fills but are not a universal safety argument. Also open are
arbitrary data-store preservation/non-aliasing with tables, root-switch
protocols, instruction fetch, real loader refinement, and whole boot/kernel
traces. High-address direct-map bypass behavior is unchanged. This is a checked
live-table and PSC-preservation step, not a complete kernel isolation claim.
