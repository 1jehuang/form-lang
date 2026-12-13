# M2: certified misses and safe TLB fills in the normalized table model

`FormLang/Architecture/BootCacheWalk.lean` discharges the live miss-to-image-walk
and universal TLB-fill preservation obligations left by `BootCache.lean`, using
`BootCacheLive.lean`. The result is a theorem about the existing X86 model's
**normalized table-word memory**, not literal byte-addressed loader memory.

## Proved contract

For every accepted paired image `b`, tenant `t`, live state `s`, virtual address,
and read/write choice, assume:

* `Live b t s`: actual checked image table words agree with the live modeled
  table cells modulo A/D, and CR3 selects t's checked root.
* `PscSound s`: every active PSC entry equals the checked root prefix for all
  virtual addresses sharing its key, including accumulated W/U/NX permissions.
* CPL is 3.

`walkFrom_image` proves every returned user leaf has the exact permitted VA
indices and corresponding frame, W bit, no global flag, and protection key 0.
It does not assume the walk started at the root. Prefix induction derives
valid intermediate tables and permissions from the sound PSC entry. Walk
induction accounts for hardware A writes using the strong live preservation
proved in `BootCacheLive`. Supervisor huge pages are excluded using their
actual accumulated U bit, not by assuming that no large pages exist.

`xmiss_walk` then proves:

```text
(xmiss s va wr).1 = some p
  -> KBootPages.Walk b (KBootPages.root t) (if wr then write else read) va p
```

There is no caller-supplied `Walk` or physical-frame conclusion. A clean cached
write that re-walks is included. `LeafImage.walk` reconstructs this relation
from the actual accepted image entries, rather than an unrelated table shape.

With the additional ordinary inductive invariant `BootCache.Safe t s`:

* `xmiss_safe` proves all miss fills preserve it. The new CPL3 leaf is
  non-global and its encoded frame is shared read-only text or t's data/stack.
  Denied and faulting walks retain the old TLB.
* `xlate_safe` extends this to hits and the unchanged direct-map branch.
* `xlate_no_cross` discharges the original `BootCache.xlate_no_cross` miss
  premise. Every successful CPL3 data translation **below KBASE** excludes the
  peer's private bytes.

These statements quantify over every allowed state/cache, not just probe
addresses. TLB safety is not asserted for arbitrary initial stale entries.
The script retains a proof that `BootCache.stale mem` cannot satisfy `Ready`.

## Actual loads and checked root switches

`Ready` combines `Live`, `PscSound`, TLB safety and CPL3. `Ready.initial` proves
it for every accepted image under the explicitly cold initialization policy.
`Ready.load` and `Ready.loads` preserve all four facts through actual X86 load
instructions, including faults and PSC/TLB fills.

`Ready.switch` proves the whole invariant for the incoming tenant after actual
`MOV CR3`, provided the source register selects that tenant's checked image
`jobCR3`. Acceptance establishes the concrete root value and clear no-flush
bit. The proof uses the existing flushing and PSC-clearing semantics, and
preserves A/D-updated table contents. Both image tenants may share PCID zero.
It does not justify setting the no-flush bit or keeping stale entries across
same-PCID root switches.

The translation-only write theorem does not assert preservation after an
arbitrary data store. No arbitrary data-store trace or full instruction trace
is smuggled into the load-trace result.

## Literal byte-walk refinement

`BootByteWalk.walkBytes` reads eight little-endian bytes per entry at
`base + 8*index` and updates the accessed bit in byte zero. `four_levels` and
`cache_corresponds` relate leaf addresses, permissions, read counts and updated
table cells to the normalized model, including faults and huge leaves. Cached
starts require `PscSound`. `segment_realizes` projects the paired ELF segment.
`realized_walk` relates a successful permitted user walk to `KBootPages.Walk`
under acceptance, job CR3 and table correspondence.

`translate_agrees` extends the relation to all translation results: exact
physical address or fault, TLB contents, walk read counts and table bytes
including D on successful write misses. `image_no_cross` permits arbitrary
prior translation requests and requires a low VA for the final probe.

`BootByteData.lean` then runs one-byte loads and stores, not just translations.
`executeByte` reads the data from byte memory, retains A/D changes on faults
and projects the updated bytes for subsequent PSC metadata. `image_peer`
proves that every byte of the other tenant's two private frames is unchanged
across any list of low-address requests. `Coupled.slice_safe` reestablishes
this for each incoming job after a checked flushing MOV CR3. `scheduled` carries
the invariant through arbitrary schedules. A tenant can change its own data
on its turn. The claim does not freeze either tenant over a whole schedule.
Requests are explicit, not decoded CPU instructions, and PSC fills still use
the normalized table view. There is no loader or speculative execution proof.

`scripts/BootCacheWalk.lean` probes all 512 leaf slots for both tenants on the
actual image. It checks cold byte-walk reads, physical leaf addresses, user
permissions, dirty re-walks and repeated writes alongside the normalized tests.
`scripts/BootCacheData.lean` also checks unaligned and final-page-byte stores,
exact readback after switches, a faulting text write and all 8192 peer bytes.

## Address interpretation is a real remaining boundary

X86's `walkL` and `pre` read `tableBase + index`. The literal image stores its
64-bit entries at `tableBase + 8 * index`. Nonzero PD/PT indices therefore do
**not** permit equating modeled memory with literal loaded memory.

The distinction is explicit:

* `ByteRealizes b raw` describes a byte-addressed 64-bit read oracle containing
  the actual ELF table cells at `base + 8*i`.
* `InterpretsTables raw model` relates those cells to normalized model words at
  `base + i`. It is not `raw = model`.
* `tableWordView_interprets` constructs the table-cell projection for any raw
  oracle. `interpreted_tables` connects it to the live table relation.
* `byteImageMem_realizes` proves that the actual second-PT_LOAD ELF byte
  projection contains those cells. `byteImageMem_tables` proves its named
  table-word interpretation satisfies the live table relation, for every image.

This table-only representation theorem is not a refinement of the real loader,
whole-machine data memory, or hardware A/D byte writes. The concrete X64CarveLow
cold witness uses the same normalized PD-index1/PT-slot1-or2 convention.
Neither result repairs the shared X86 model by silently changing its addresses.

The executable regression explicitly demonstrates the seam: for both tenants,
literal byte-cell memory faults on the private-page probe under current X86
addressing, while the named normalized image projection succeeds. This is a
retained counterexample to an unqualified literal-memory refinement claim.

## Verification

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Architecture.BootByteData
python3 scripts/check-proof.py FormLang/Architecture/BootByte{Walk,Data}.lean scripts/BootCache{Walk,Data}.lean
lake env lean --run scripts/BootCacheData.lean .lake/serverless/paired.elf
lake env lean --run scripts/BootCacheWalk.lean .lake/serverless/paired.elf
```

The audit checks the listed public proof dependencies against only `propext`,
`Classical.choice` and `Quot.sound`. There is no new axiom or `sorry`. The proofs
use general index/prefix/walk induction. Concrete tenant layout calculations
split only the two tenants and three upper levels, not 512 table indices.
The upper-layout helper was profiled and factored to filter user slots before
computing pointer fields. It may still take roughly 0.5 to 1 second under load.
This finite shape calculation is needed to connect the generic induction to
these concrete checked root/frame constants.

The executable part reads the actual paired ELF and checks acceptance. For
both tenants it exercises all 512 PT slots for reads and translation-only
writes, dirty cached writes, raw global/local TLB-slot safety, and all 4096
live table words modulo A/D. It checks root/PDPT faults, supervisor huge-page
faults, three same-PCID root switches on the shared stack VA, and the explicit
literal-byte/normalized-memory difference. Those tests are regressions, not
the proof of the universal contracts above.

## Still not claimed

A literal byte-loader/CPU-memory refinement, multi-byte atomic stores,
fetch isolation, arbitrary or no-flush root-switch protocols, finite cache
capacity/speculation, execution under another architecture/world model, or
end-to-end boot/kernel isolation. High-address direct-map bypass behavior is
unchanged, so the peer-exclusion theorem retains its explicit low-VA premise.
