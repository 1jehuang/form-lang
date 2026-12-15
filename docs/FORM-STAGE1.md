# Stage1 self-hosting in Form

Let `p = stage1 src dst`. `HostABI src dst` specifies word addresses
`src = 2^20` (`0x100000`) and `dst = 2^21` (`0x200000`) by `PowTwo`.
Use `abi_src src dst h` and `abi_dst src dst h` for the two `IsCount`
arguments below. The proofs also work at other generated addresses, without
requiring separate input and output regions or initialized registers.

* `StageSpec.stage1_build` proves a terminating source `Eval` for `IsStmt a`
  when the caller supplies `ser a` at `src` (`InputAt`). The final state
  contains `assemble (compileStmt a)` at `dst` (`OutputAt`). These predicates
  constrain the indexed words, not the entire memory. `stage1_spec` packages
  this for `WireStmt` inputs. `StageSelfHost.stage1_self` takes `a = p`.
* `StageGenerations.stage1_generations` retains that self-build's final state
  `t` and cost vector and proves `MachineCompiler src dst p (mem t)`.
  The next build fetches instructions at `dst` from **that final memory**.
  Its data state can be different and must contain the next serialized
  `WireStmt` at `src`. Taking `p` again via `wire_stage1` gives another
  build of the same assembled words.
* `StageTransfer.stage1_transfer` starts instead from any state already
  satisfying `OutputAt dst p t`. This image is a caller premise here,
  not in `stage1_generations`. Neither theorem assumes `CompilerSpec`.

`MachineCompiler` provides a `BinaryRun`, exact output and `Executes` for
that output. `Executes` transfers a supplied source evaluation with its own
cost vector. It does not guarantee termination of arbitrary programs or
identify their cost with compilation cost. These are modeled word fetches,
not evidence of a physical loader, hardware timing or host executable run.

## Which program was checked?

`python3 scripts/test-replay-native.py -v` uses the RV64 compiler's actual
serialized output for `bootstrap/stage1.form`. It checks all 2,172 words
against an independent serialization of the 718 prefix rows, including
padding and both branch arms. The test constructs a Form statement from
those words, replacing only the ABI load immediates with `src` and `dst`.
The Form checker accepts the identity function as a proof that any
predicate of `stage1 src dst` holds of that reconstructed statement. The
same proof fails at `rowAgreement` if the initial `L 3 1` becomes `L 3 2`.
This tests agreement with the shipping fixture. The external test's
translation from words to constructors is not a kernel theorem or a build
dependency.

[BootBuild](FORM-SELFHOST.md) constructs the initial memory and uses the
self-built compiler for every admitted Sys text, not just this fixture.

## Checker evidence

Run each endpoint independently from the repository root:

```sh
./form --check FormLang/StageGenerations.form
./form --check FormLang/StageTransfer.form
```

Both exited 0 and checked their named theorems by term. In scratch copies
with sibling imports and unchanged proofs, each single mutation exited 1:

| Mutation | Declaration failing type checking |
| --- | --- |
| Use initial `mem s` instead of final `mem t` in `GenerationsS` | `stage1_generations` |
| Require `OutputAt src` instead of `OutputAt dst` in the concrete transfer premise | `stage1_transfer` |

These are rejection tests for the proof terms, not impossibility proofs.
