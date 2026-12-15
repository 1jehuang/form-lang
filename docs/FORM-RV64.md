# Scalar execution in native Form

Import `RvExecute` for the execution theorem and `Rv64` for encoding and
lowering. A client can import both in either order.

## Contract

`rv_compile_execute` takes `Eval a s v x`, `RvAdmission d w gp (compileStmt a) s start body`
and `RvSync gp s t`. It derives `Image` and `MRun` via `compile_image`,
`eval_stmt` and `compile_run`. For an ISA image and terminating `MRun`
already in hand, use `rv_execute` directly. Neither takes a simulation or
target path as input.

Eliminate `RvExecution` with a continuation receiving `n`, `u` and proofs of:

* `IsCount n` and `RvTally` on the source fetch graph from zero to
  `pc (span src)`, retaining the original source vector `x`.
* `rvRuns MSt (rvDispatch d w body) zeroN t (rvLength body) u n`.
  The dispatch relation fetches **encoded words**, decodes them, then
  applies `rvMachine`. PCs here count instruction slots, not bytes.
* `RvSync gp v u` and `RvStopped d w body u`. The latter provides both
  the encoded ECALL fetch and a contradiction from **any** outgoing step.

`RvTrace` lifts a reachable edge using `rv_transfer`. `RvPathLift` inducts
on `Steps`, extending a reachable prefix for each recursive call. The same
edge contributes its installed chunk width to the source tally and that
many retirements to the target path. A taken jump costs its own width, not
its displacement. A repeated PC is charged again. `rv_tally_steps` erases
the meter. `RvHalt` excludes a conflicting body fetch by the strict flat
bound and eliminates the singleton tail. ECALL has no machine transition
and is not retired. This is an existence proof for a matching terminating
trace, not determinism of all target runs or a cycle bound.

## What admission still requires

* Supply a doubling function with `RvDouble`, natural modulus `w` and
  natural base `gp`. RV64 interpretation requires choosing `w = 2^64`.
  The theorem does not infer the architectural modulus from `IsCount`.
* Provide the witnesses normally hidden in `RvLowerA`: start zero, an
  `RvPlace` layout, and the end slot equal to `rvLength body`. The output
  is `rvText body`, including the appended sentinel. Homes require source
  register indices below 27, mapped to x5 through x31. Branches and jumps
  must resolve in range against that same start table. `rv_install`
  derives actual placement for each source fetch.
* `RvSafeAt` covers every reachable source prefix and matching installed
  expansion, not just a chosen final state. `RvPre` requires numeric LI
  digits including shift, residue and sign-extension checks, in-range
  arithmetic operands and nonoverflowing addition, and valid load/store
  values and scaled addresses below `w`. See `RvSafe` and `RvDigits`.
* `RvSync` requires target x0 zero, x3 equal to `gp`, related register
  banks and related memory at `gp + 8*a`. These are mathematical graphs.
  Hardware mapping, alignment, permissions, interference, physical fetch,
  trap handling and a loader are not proved here. The machine models the
  lowered subset, not arbitrary RV64 programs. In particular AND is used
  for zero/all-ones masking. No new axiom or hardware timing premise is used.

## Rechecking

```sh
for m in RvTrace RvPathLift RvHalt RvExecute Rv64; do
  ./form --check "FormLang/$m.form" || exit 1
done
```

For negative controls, copy the sibling `.form` files as regular files
into private scratch. Check the unmodified copies first. Make one change
per fresh copy and require exit 1 at the named declaration, not an import
or parse error:

| Module | Mutation | Rejected declaration |
|---|---|---|
| RvTrace | Pass zero instead of `rvLength c` to `k` | `rv_edge_lift` |
| RvPathLift | Return `n` instead of `addN m n` | `rv_lift_path` |
| RvHalt | Require the fence encoding instead of ECALL in `RvStopped` | `rv_stopped` |
| RvExecute | Replace the run index `n` by `succN n` in `RvExecution` only | `rv_execute` |
| Rv64 | Replace `P w` by `P (rvEncode rvEcall)` in exact readback | `rv_lower_word_exact` |

A separate scratch control used `compileStmt (basic fence)`, identity
starts, `rvOneI rvSfence` and `rv_place_one` from `RvStmt`. The singleton
source fetch (`fetch_cell` followed by singleton elimination) discharges
`RvPre` as `VoidP -> VoidP`. `compile_run` applied to `eval_basic fence s`
supplies the source run with cost `bcost fence`. The resulting
`rv_fence_execute` checked with only doubling, natural modulus/base and
initial synchronization as inputs. Replacing the body by `rvOneI rvEcall`
failed at `rv_lower_fence`.

For this specialization the native checker accepted the proof via
`rv_share d hd ProbeExecution rv_execute`, where `ProbeExecution : Prop`
is the exact universally quantified type of `rv_execute` and `hd : RvDouble d`.
Direct application in the original large example failed type checking.
`rv_share` is a proved identity on proofs, not an additional premise.
The [shipping checker](FORM-HOST.md) now accepts a combined client importing
`RvExecute` and `Rv64` in either order, including both `rv_scalar_run` and
`rv_compile_execute`. See [execution after ELF reload](FORM-ELF-EXEC.md)
for the corresponding file-level result.
