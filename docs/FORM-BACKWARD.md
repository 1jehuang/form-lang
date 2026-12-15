# Recovering source runs from compiled code

Given `AsmWF a`, every completed run of `compileStmt a` yields a source
evaluation with **the same final state and the same resource vector**.
`compile_complete` constructs that evaluation. Unlike `machine_eq_source`,
it does not take an existing source evaluation to compare against.

```sh
./form --check FormLang/Backward.form
./form --check FormLang/BackwardEscape.form
```

The first command checks the proofs through `binary_diverge`. The second
checks why the assembly condition matters. Both use the [Form compiler
relations](FORM-COMPILER.md#source-machine-and-cost), not an executable
parser, a host ELF loader or a hardware model.

## Which theorem to use

Fix a statement `a` with `AsmWF a`, input state `s`, final state `t` and
cost `c`. The following equivalences are pairs of implications (`Both`):

| Theorem | Target equivalent to `Eval a s t c` | Additional requirements |
| --- | --- | --- |
| `compile_iff` | `MRun (compileStmt a) s t c` | None |
| `binary_iff` | `BinaryRun m b (compileStmt a) s t c` | `WireStmt a` and `At m b (assemble (compileStmt a))` |
| `loaded_iff` | The same binary run with instruction memory `loadImg m b (assemble (compileStmt a))` | `WireStmt a` and `IsCount b`, with arbitrary prior memory `m` |

Use `compile_complete` or `binary_complete` for the reverse implication
alone. The forward theorems `compile_run` and `source_to_output` do **not**
require `AsmWF`. In `BinaryRun`, instructions are decoded from four words
each in a fixed memory, distinct from the evolving data state. `At` requires
unique reads of the assembled words, not a fresh buffer or zeroed surroundings.
`binary_to_machine` reconstructs the machine path before `compile_complete`
recovers its source evaluation.

`diverge_preserved` and `binary_diverge` turn `NoRun (Eval a) s` into the
absence of a completed target run under the corresponding conditions.
Completion means reaching the exact image end. This does not distinguish
an infinite execution from one stuck elsewhere, prove progress, or bound
hardware time. The vector retains instructions, loads, stores, branches
and flushes, not just a scalar or an upper bound.

## Why inline assembly needs a condition

`AsmWF` has constructors `wf_basic`, `wf_seq`, `wf_ifz`, `wf_whilenz` and
`wf_asm`. It covers both arms of a conditional, without requiring either
arm to run. For `asm d`, supply `Image d` and `BlockWF d`. At every cell
and every state with a guard decision, the instruction's displacement must
have a natural local base and land inside the block or exactly at its end.
Checking only already existing local edges would miss a jump before the
start that becomes possible after relocation.

[BackwardEscape.form](../FormLang/BackwardEscape.form) proves the distinction
from wire validity. `escapeStmt` is `asm [jmp 2]` followed by `fence`.
The isolated jump lands at 2, not the block end 1. There is no instruction
there to return to 1, so the source has no completed evaluation on any input
(`escape_isolated`, `escape_source`). In the compiled two-instruction image,
2 **is** the end. The single jump skips the fence, preserves the input state
and costs `brC`, both in machine code and after loading the assembled words
(`escape_machine`, `escape_loaded`). `escape_wire` proves `WireStmt` and
`escape_not_wf` rules out `AsmWF`. Wire validity alone cannot justify reversal.

## How the proof finds the source run

1. `BackwardSteps` counts actual transitions independently of costs, even
   for zero-cost instructions. `BackwardPeel` extracts a decision from the
   trace and uses unique fetch to identify the guard. No oracle for deciding
   arbitrary register reads is assumed.
2. `BackwardBlock.block_exit` reconstructs the local assembly path up to
   the block end and retains the remaining outer trace. At an empty block
   the whole trace remains. The suffix may later re-enter the block.
3. `BackwardStmt` and `BackwardControl` prove `decompose`. At a natural
   placement `p` in a unique fetch relation `F`, `CodeAt (Zone F e)` puts
   the code there and excludes endpoint `e` from its cells. A counted path
   from entry to `e` splits into an `Eval` prefix and a path from
   `afterStmt p a` to `e`, sharing the intermediate state. The charges sum
   to the original vector and the suffix has at most the original step count.
   A nonzero loop test executes the body and a back jump. The next visit
   has strictly fewer steps and starts in the body's post-state.
4. `Backward.complete_at_end` specializes the split to a halting statement
   end. No step can start there, so the suffix changes neither state nor cost.
   The compiled image supplies uniqueness and this halt at its own end.
