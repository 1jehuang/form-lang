# M2: actual mixed loads/stores preserve checked tables and peer data

`FormLang/Architecture/BootCacheData.lean` extends `BootCacheWalk.Ready` from
loads to actual X86 stores and finite mixed load/store traces. This closes the
arbitrary data-store preservation and peer-data equality obligations in the
**normalized table-word model**, not the complete original M2 milestone.

## Universal proved contract

For every accepted paired image `b`, tenant `t`, and state `s`, `Ready b t s`
requires the existing checked-image live table relation, active root selection,
sound active PSC entries, safe TLB entries, and CPL3. It does not assume that
arbitrary initial caches are safe. `Ready.initial` in `BootCacheWalk` supplies
a non-vacuous cold state for every accepted image.

* `write_private` proves that every successful write translation below `KBASE`
  targets one of the active tenant's two private frames. Old safe TLB entries
  need not preserve virtual-slot correspondence, so the proof uses their
  physical-frame safety rather than imposing a stronger new invariant.
* `private_ne_table` separates every byte of either tenant's private frames
  from every normalized table entry of both tenants. `tables_store` therefore
  preserves checked table words for an arbitrary natural-number payload.
* `pre_tables` proves that checked root-prefix decoding depends only on table
  words modulo A/D. `pscSound_tables` transfers soundness between memories
  realizing those tables without requiring their arbitrary payload bytes to
  agree modulo A/D. A global `SameMem` premise would incorrectly constrain
  real data stores.
* `Ready.store` preserves all four `Ready` components through the existing
  `X86.step (.st ra rs)`, including faults, clean-entry re-walks, hardware A/D
  updates, PSC fills, TLB fills, and unrestricted payload writes.
* `walkFrom_private`, `xmiss_private`, and `xlate_private` prove that hardware
  translation updates leave every private byte of either tenant exactly
  unchanged. Walk induction tracks both intermediate checked table addresses
  and the returned leaf address, including supervisor or huge-page fault paths
  and sound cached-prefix starts.
* `store_peer`, `load_peer`, and `mixed_peer` prove exact peer-private-byte
  equality, not equality only modulo A/D. `Ready.mixed` preserves `Ready` for
  arbitrary finite lists of actual loads/stores satisfying `LowTrace`.

`LowTrace` bounds each event's **evaluated** address register in the state
produced by all previous events. It is not a bound on initial register values.
In particular, a load may overwrite a later address register, so bounding that
register only at trace entry would be unsound. Register choices and store
payload values are otherwise unrestricted.

## Explicit address interpretation and low-VA boundary

`TableAddr a` means `a = (root tenant + level)*4096 + index`, with level below
4 and index below 512. The X86 walker reads normalized words at `base + index`.
Literal ELF 64-bit entries instead begin at byte address `base + 8*index`.
This result uses the named normalized `imageMem` projection and the existing
`Tables` relation. It does not identify either with a literal loaded byte
memory. See `M2-CACHE-WALK.md` for the separate table-only interpretation
relation and its retained literal-memory counterexample.

The low-VA condition remains part of the statement. The X86 direct-map branch
is supervisor-only: `high_store_user_faults` proves a CPL-3 store to `KBASE+p`
faults and leaves memory unchanged, while `high_store_bypass` proves that at
CPL ≠ 3 it writes physical address `p` with no further permission check. A
supervisor-mode store through the direct map can therefore overwrite a
peer-private byte. No unqualified whole-address-space store-isolation claim is made.

## Validation performed

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Architecture.BootCacheData
python3 scripts/check-proof.py FormLang/Architecture/BootCacheData.lean scripts/BootCacheData.lean
lake env lean --run scripts/BootCacheData.lean .lake/serverless/paired.elf
```

All three commands passed on the actual accepted paired ELF. The script audits
all 16 public theorem dependencies against only `propext`, `Classical.choice`,
and `Quot.sound`. There is no new axiom or `sorry`. The repaired walk induction
supplies its recursively accumulated W/U/NX values explicitly. General prefix,
walk, and trace inductions establish the universal claims, not enumeration of
the regression addresses. The finite upper-layout helper splits two tenants
and three upper levels and took about 0.8 to 1.2 seconds in proof checks. It
connects the generic induction to this checked concrete layout, rather than
enumerating the 512 entry indices.

The executable regression checks both tenants over all 512 PT slots at offsets
0 and 4095 using actual loads/stores and payloads above the modeled PTE width.
It covers clean TLB entry write re-walks, dirty zero-walk hits, denied shared
text writes, peer and absent slots, supervisor and upper-level faults. After
these operations it checks all 4096 table words modulo A/D, sampled PSC-prefix
soundness, raw TLB-slot frame safety, and exact equality of all 8192 peer data
bytes. It also checks four same-PCID checked-root activations and the explicit
high-VA peer overwrite counterexample. These finite runtime checks supplement,
not replace, the quantified theorems.

## Original full M2 boundaries still open

This is not literal byte-loader/CPU-memory refinement, instruction-fetch
isolation, or a whole boot/kernel execution proof. It does not repair the
existing high-address direct-map bypass. Arbitrary instruction traces,
unchecked root changes, no-flush/same-PCID stale-cache protocols, arbitrary
initial cache contents, finite cache capacity, speculation, and another
architecture/world model remain outside this contract. Checked `MOV CR3`
activation is proved separately in `BootCacheWalk.Ready.switch`; the mixed
trace datatype itself contains only loads and stores. Real byte-addressed
hardware A/D writes and whole-machine memory interpretation remain open.
No hardware cycle or end-to-end kernel-isolation guarantee is inferred.
