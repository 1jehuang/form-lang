# Linking checker collection to the RAM walks

`RamLinkSweep` constructs the collection alternative of `RKCollect` used
by `RKCommit`. It imports the real `RamKernel`, `RamKernelCarry` and
collector proofs. It does not assume semantic preservation of the roots.

```sh
for m in Collect Roots Sweep Examples; do
  ./form --check "FormLang/RamLink$m.form" || exit 1
done
```

## Proved

* `ram_link_collect` builds the movement relation by eliminating `HeapMoved`
  with the atom and pair copies. It supplies closure, tags, free indices
  and movement to `rk_forwarded`. The output is the collector branch with
  `rrCold`, not the input memo. The forwarding function reads the surviving
  link at old address +3, not the rank of the old slot.
* `ram_link_roots` proves `RKRootWords` on every word from `rkPairs g k1`
  inclusive to `rkPairs g (succN m)` exclusive. `rc_seed` and `heap_back`
  establish membership in `RcDomain`. `rc_relocate` establishes the final
  word value from the ordered walk. These are separate obligations.
* `ram_link_sweep` applies the first theorem to the second. For arbitrary
  input memo `J` it produces `RKCollect g m (R zeroN) J (B zeroN) (R n)
  rrCold (B u)`. The checker can therefore use `rk_collect_rows` with
  its own pre-collection rows and memo safety. Neither `RKCarry` nor
  `RKRootWords` is a premise of the combined theorem.
* `rl_both_words` and `rl_missed_type` test the physical root contract.
  One global at words 2 and 3 points twice to old address 7 with link 1.
  Updating both words to 1 works. Clearing word 3 instead fails even
  though word 2 agrees. This fixture tests the root interface only.

## Required evidence

`n` counts old records, `m` counts globals and `u` counts scanned root
words. `RcTrace`, `RcLinks`, `HeapRank` with initial rank zero, the field
columns at offsets 0, 1, 2 and 5, the two argument laws and `RcAligned`
are inputs. So are the root layout and order, paint trace `RcRoots` and
update walk `RcWalk G B u (rcLookup G B)`. `RLCover` supplies, per checker
word, in-range root and old-record indices, their address equalities,
agreement between paint and mark snapshots and between relocation and
copy snapshots at the old +3 word, and separation of that link from the
root stores. It does not supply liveness or the final root value.

These are block-model proofs. They do not derive the traces, alignment,
coverage, snapshot agreements, or actual memo clearing from Sys execution.
No checker primitive or trusted assumption was added.

## Observed checks and open numeric specialization

The four commands above passed on host SHA-256
`a626f37fe997c88a38aeeffb0d1de57549a7da412de7866d79600c03b353417c`.
Private mutations exited 1 at `ram_link_collect` when replacing the output
memo with `J` or the raw forwarding map with `F`, at `ram_link_roots`
when using `rcRaw (R n)` instead of `rcLookup G B` as the walk values,
and at `rl_both_words` when substituting `rlShort` for the new root table.

The **separate numeric rewrite specialization is open**. A scratch client
applied `ram_kernel` to `rk_ram_call` and `rk_ram_calls`, and
`ram_kernel_wire` to the same call relation, retaining `RKLayout` and
`RKFinish` as premises and both original conclusions. Even imports alone
failed. For K = `RamKernel`, A = `RamKernelAdapter`, C = `RamKernelCarry`,
the native checker reported these declarations before reaching the client:

| Import order | Diagnostic declaration |
| --- | --- |
| KA, KAC | `rr_local` |
| AK, AKC | `RKTest` |
| KCA | `rr_blocks` |
| CKA | `rr_intern` |
| ACK | `RKDispatch` |
| CAK | `rk_do_commit` |
| `RamRewrite` then KA | `RKStream` |

A private replay of `bootstrap/term.form` using the `scripts/form_terms.py`
parser oracle measured 108,175 actions for KA imports, 108,644 with the
client (338,920 source bytes). Neither the 524,288 action cap nor the
768 KiB source cap binds. KA exhausted the 192,000,000 fuel budget in
`rr_local` (declaration 654). AK had 5,694,926 left after committing
`rk_sim`, short of the 7,483,584 collection charge before `RKTest`.
The diagnostic names agreed with native checks. These fuel readings are
observations, not a theorem or an alternative acceptance test. Screening
34 schedules with a single dependency imported before KA or AK also found
no fit. This does not exclude all possible orderings.

A scoped refactor to test is to derive memo safety and the represented
result together in the rewrite rules, keeping existing projections for
other clients. The adapter currently invokes `rr_rewrite` or `rr_intern`
for safety in addition to the call made for the result. The three adapter
proofs consumed 26,090,212 units in A alone. Also measure the 19-rule
`rr_blocks` instantiation (17,796,627 units in KA). These costs are not
predicted savings. Recheck the full client after any refactor.
