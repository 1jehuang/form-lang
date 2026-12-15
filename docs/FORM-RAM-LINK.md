# Linking checker collection and numeric rewrite to the RAM proofs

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

## Collection checks

The four commands above passed on host SHA-256
`a626f37fe997c88a38aeeffb0d1de57549a7da412de7866d79600c03b353417c`.
Private mutations exited 1 at `ram_link_collect` when replacing the output
memo with `J` or the raw forwarding map with `F`, at `ram_link_roots`
when using `rcRaw (R n)` instead of `rcLookup G B` as the walk values,
and at `rl_both_words` when substituting `rlShort` for the new root table.

## Numeric rewrite to typed rows

```sh
for m in RamRewrite RamRewriteClosed RamRewriteExamples RamKernelAdapter RamKernelLinked; do
  ./form --check "FormLang/$m.form" || exit 1
done
```

**Proved.** `RamKernelLinked.ram_kernel_linked` specializes the two
[RAM kernel theorems](FORM-RAM-KERNEL.md) to `rk_ram_call`. For the
production `RKLayout` and `RKFinish g c b rk_ram_call ...` it yields

```text
Both (Both (RKDone w n H M g) (RKTyped g H M (out dest)))
     (RKStream I start (rkPairs (succN start) (I start)) w)
```

No callback law is a premise. `rr_local_safe`, `rr_apply_safe` and
`rr_subst_safe` each eliminate one numeric block result, retaining both
memo safety and representation at the returned pointer. The old graph
lemmas project the second component. The three adapter ports use the
paired theorems directly, with `rk_ram_calls` packaging them for
`ram_kernel`. The relation itself still selects `rrRewrite` at operation
0 and `rrIntern` at tag 4. The wire proof uses the very same finish.

`rr_share` eliminates the input representation at the constant family
`P -> P`. `rk_layout_share` does likewise with the layout. These let the
checker reuse closed proofs without expanding their bodies under every
caller binder. Neither supplies `P`: the arguments are `rr_rewrite`,
`rr_intern` and `ram_kernel` respectively. All nineteen block proofs are
checked. No change to the checker, assumptions or numeric transitions.
The finish still requires a successful block history including the
collection relation. This does not derive the history from Sys execution.

**Observed.** The five checks above passed on the same native host as the
collection checks. `RamRewriteClosed` supplies a cold skip path and
`RamRewriteExamples` checks stale memo, wrong lift and wrong return
counterexamples. A private client also applied `rk_ram_local` to
`rr_flat_path`, obtaining both safety and the represented local graph.
Private mutations rejected with exit 1:

| Mutation | Diagnostic declaration |
| --- | --- |
| Use input memo safety for output | `rr_subst_safe` |
| Remove nonzero argument premise | `rr_subst_safe` |
| Replace intern tag 4 by 3 | `rk_ram_apply` |
| Use the success word instead of the count for typed rows | `ram_kernel_linked` |
| Start pair counting at the header, not its successor | `ram_kernel_linked` |
| Pass only the local proof instead of all three ports | `ram_kernel_linked` |

A private replay of `bootstrap/term.form` using `scripts/form_terms.py`
measured 109,974 actions, 344,087 source bytes in 49 files and 2,661,235
fuel left out of 192,000,000. With the adapter first, `rr_blocks` cost
14,264,941 units versus 17,796,627 in the previous kernel-first probe.
The old adapter's three proofs alone cost 26,090,212 in isolation.
The new paired proofs and their three adapter aliases together cost
2,265,521 in the linked closure. These are observations for particular
import schedules, not guaranteed savings or alternative acceptance tests.
