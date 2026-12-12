# M2: a checked walk does not certify a TLB hit

`FormLang/Architecture/BootCache.lean` uses `FormLang.X86` directly. At the
shared stack VA `0x204000`, give A a stale global user translation to B's
stack (PFN 274). With zero memory and an empty paging-structure cache (PSC),
`walkFrom` faults but `xlate` returns B's byte (`empty_tables`). Even a
flushing `MOV CR3` to A's root leaves this hit intact for **any** memory
(`stale_hit`). No image passing `KBootPages.check` admits that read via A's
`Walk` (`stale_not_walk`). This is a counterexample from arbitrary initial
cache state, not a claim that the checked image creates the global entry.

## What closes the hit path

`Safe t s` constrains user entries of the active PCID to the read-only shared
frame or t's two private frames. It also requires `NoGlobalUser`, including
global slots hidden by local ones. Supervisor entries may remain: `hit_no_cross`
uses CPL3 and `allowed` to derive U before applying the frame constraint to
`look`. This proves peer exclusion, not exact VA-to-frame correspondence.

* `invlpg` and `invpcid` preserve safety by removing entries. Type 2
  `invpcid_all_safe` establishes it even from an arbitrary TLB.
* `flush` needs only `NoGlobalUser` and a clear no-flush bit to establish
  safety for the incoming tenant. It clears that PCID, not every PCID.
  `flush_walk` proves the resulting `walkFrom` starts at the new root.
  Neither theorem selects or validates the root for the caller.

## Remaining boundary

`xlate_no_cross` covers successful CPL3 data translations below `KBASE`.
The model's higher addresses bypass permission checks via the direct map.
The hit branch needs no walk fact. On `hitOk = false`, including writes to
clean cached entries, the caller must relate a successful `xmiss` to a
`KBootPages.Walk` for the checked image, tenant root, access and byte pair.
Only then does `KBootPages.no_cross` apply. Still needed for execution traces:
link live memory and CR3 to the image accounting for A/D updates, justify PSC
starts after fills, and prove TLB fills preserve safety. This is not a fetch
or end-to-end boot theorem.

## Check and audit

```sh
f=FormLang/Architecture/BootCache.lean
python3 scripts/check-proof.py "$f"
{ cat "$f"; awk '/^(private )?theorem / {print "#print axioms FormLang.Architecture.BootCache." ($1=="private"?$3:$2)}' "$f"; } | lake env lean --stdin
```

All 11 theorem dependencies are confined to `propext`, `Quot.sound` and
`Classical.choice` or use no axioms.
