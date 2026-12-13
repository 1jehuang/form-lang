# M1 acceptance audit, 2026-12-12

**The native compiler now reproduces itself.** The ordinary bootstrap at
`3a32789` uses two native RV64 generations, comparing both outputs with the
pinned seed. `python3 scripts/check-lean-free.py` runs this in an isolated kit
without Lean, Lake or the host parser. See [current commands](M1.md). This
is a concrete QEMU result, not a proof of the host or physical loader.

`NativeBootstrap.compiler` calls `Validated.check` before serialization.
`NativeBootstrap.agreement` covers NUL-free input fitting the text region:
reference acceptance plus 64-bit numeral bounds reaches the compiler body
with the reference Form image. Rejection clears both output cursors. Native
lowering has additional representability and capacity conditions.

The following sections preserve the earlier **Form-only** checkpoint and its
historical adapter requirements. They are not the current bootstrap procedure.

See [native fixed point](M1-FIXED-POINT.md) for the newer proof chain and
remaining assumptions. All historical numbers below predate the native seed.

## Earlier Form pipeline and controls

`Stage2.pipeline` is now generated from `Stage2.SysCompiler.compiler`, a Sys
composition of the explicit `ValidationSys.frontend` and `SysCodegen.codegen`
ports plus the output-end store. These are constructed from arithmetic,
memory and control combinators, not `emit` of the old whole program.
The initial port preserved the former complete syntax. The production pipeline
now additionally runs `SysValidate.guard` and skips code generation on a nonzero
status, clearing `LENW` instead of leaving a stale successful cursor. The seed
and compiler digest have been regenerated after native, self-interpreted and
reference outputs agreed byte for byte. The accepted-input correctness and
fixed-point contracts still hold, now through the guard. `pipeline_reject_trailing`
proves the full compiler clears the output cursor for the `F F` counterexample.
`Stage2.pipeline_prefix_agreement` covers fetched Form execution for any
bounded NUL-free input where `parseN` finds a first statement. Empty remainder
produces the reference words and exact end. Any nonempty remainder clears
`LENW`, even when the trailing tokens do not form a second statement.
This closes the historical **Stmt-only construction** gap in rows 6 and 7
below. The guard universally rejects a suffix after a valid serialized prefix,
not arbitrary malformed prefixes or invalid raw opcodes. General parser
rejection and native ELF reproduction remain open. `scripts/compiler-rejection.sh`
checks `F F` and `F0` on the actual RV64 seed, with no reference parser at runtime.

The native RV64 adapter `compile-image.sh` also accepts a valid empty image,
checks the input fits below `IN`, and rejects a missing, unaligned or out-of-span
output cursor. `test-compile-image.py` exercises those guards independently;
actual QEMU seed runs for `A 0` and `F` produced zero and four Form words.
These host checks do not prove total parser agreement for arbitrary bytes.

## Malformed-prefix admission

The prefix `0 5 0 0 0` is not a statement, but the streaming frontend emits
exactly the same intermediate words as `F`. Before admission was added, the
shipped seed produced `(5,0,0,0)` for this input under QEMU. The theorem
`Stage2.PrefixCheck.collision` explains why comparing serialized lengths alone
cannot fix the problem.

`Stage2.PrefixCheck.scan_eq` proves a pending-statement counter finds exactly
the reference parser's unconsumed suffix, or fails if no statement parses.
`PrefixCheck.checked` covers every NUL-free input fitting the text region:
either this preflight rejects an invalid prefix, or executing the fetched
Form compiler rejects trailing tokens or publishes the reference output and
exclusive end. `PrefixCheck.records_iff` proves the per-record field tests equivalent to
successful decoding and exact re-encoding, including negative-zero and
padding rejection. Neither a statement tree nor a decoded instruction list
is needed by the recognizer.

Both `compile-image.sh` and `bootstrap-rebuild.py --text` use the same
Lean-free Python adapter before token boundaries are lost. It checks the
first statement only. Valid-first-statement suffix controls still exercise the
compiler's own guard. The host additionally rejects operands outside RV64
word range. `scripts/bootstrap.sh --check-reference` compares 16,518 adapter
cases against Lean and checks prior output survives malformed input in both
paths. This is differential evidence, **not** a refinement proof for Python.
The raw seed alone still needs an in-Sys prefix validator, and the bounded
host and native machine arithmetic remain external obligations.

## Sys raw-record traversal

`Stage2.SysRecords.scan` now checks a span of raw words, not just a single
loaded record. The input is a word cursor in r16 and remaining word count in
r21. `scan_spec` proves termination, memory equality, exact status, and a
cursor inside the original span. Success consumes the full span. The loop
rejects a final one-, two- or three-word fragment before loading another
record. `compiled` relates status zero to exact decode/re-encode agreement on
the Form ISA. The reference bootstrap runs 1,500 field controls and 18 span
controls, including preexisting status and nonzero memory after short inputs.

This is a proved component, not yet the shipped compiler's source validator.
The production compiler must identify raw spans **before** losing token type,
check the count against the available input, preserve finite-word bounds,
and invoke the operation. Do not remove either adapter's preflight or change
the native seed pins until the complete integration has passed.

## Ten original requirements

**Proved** means a Lean result within the stated model and hypotheses.
**Observed** means an executable check on these inputs. **Open** identifies
what the evidence does not establish. Names below refer to `FormLang`.

| # | Requirement | Evidence and remaining work |
|---|---|---|
| 1 | Calls, frames, return addresses and bounded stack in cost | **Proved:** `Sys.Call.bsteps_isa` implements dispatch with return tags. For recursive `tri`, `triCost_eq` gives the exact body cost and `tri_isa` gives machine execution and unchanged final memory outside `2n+1` stack words. `tri_peak` proves and attains that bound at instruction prefixes. `BSteps.bounded` lifts local `BlocksBounded` certificates to all dispatcher prefixes with cost at most the derivation cost plus the final branch. **Open:** infer and enforce concrete depth budgets for production calls. |
| 2 | Tagged unions and `match` in `Sys` | **Proved:** `Sys.Data.mkRect_spec` checks construction and `Triple.matchT` verifies dispatch to the indexed arm. `construct` and `matchTag` are `Sys` operations. |
| 3 | Arenas, linked trees, separation assertions over `MSt.mem` | **Proved:** `Sys.Arena.alloc_arena` splits sufficient space while preserving a frame. `getLeft_spec` reads a child and `setVal_tree` preserves the separated tree assertion on value update. |
| 4 | Std.Do / `mvcgen` to `Triple` | **Proved:** `Sys.Wp.sys_of_do`, `swap_isa` and `Sys.WpCtl.Triple.of_D` bridge straight code and successful fuel-indexed control flow. `WpCtl.orDefault_D` exercises `mvcgen` on a branch. |
| 5 | Strings, byte buffers, source in and binary out | **Proved:** `Sys.ByteMem.rdLE_wrLE`, `bulkCopy8_spec` and `Stage2.pipeline_with_length` cover byte operations and the memory contract. Input is NUL-terminated character words at `TXT`, output starts at `OUT`, exclusive end at `OUT-1`. **Observed:** host loading and little-endian file extraction. **Open:** these are not verified `Sys` file operations or a general string implementation. Empty output is supported (below). |
| 6 | Port lexer, parser and AST to `Sys` and agree with Lean | **Proved:** `Front.fin_lex_parse` and `front_correct` stream `ser s` for `parse cs = some s`, no embedded zero, `TXT + cs.length < IN` and correctly loaded input. `ValidationSys.frontend` implements the Sys port. **Open:** put the preflight in Sys so the binary rejects malformed prefixes without adapter help. |
| 7 | Port `compile` to `Sys` and agree with stage 0 | **Proved:** `SelfHost.Stage1.stage1_spec` satisfies `CompilerSpec` for every `Stmt` supplied as `ser s` at `IN`, writing `assemble (compile s)`. `Stage2.stage1_with_length` also proves the end in register 9. `SysCodegen.codegen` supplies the Sys port used by the pipeline. |
| 8 | Stage-0-built stage 1 equals stage 0 on all inputs | **Proved:** `M1Acceptance.stage1Image` executes the emitted Form image on every serialized `Stmt`. `pipelineImage` covers every accepted text under #6. Both prove word equality and exact end, not just a matching prefix. **Observed:** both concrete images match Lean. **Open:** These quantifiers do not cover arbitrary byte streams or certify the finite host runner. |
| 9 | Stage-1 binary compiles itself with byte identity | **Proved:** `Stage2.stage1_fixpoint`, `two_generations` and `text_fixed_point` give source and Form machine fixed points. The next machine fetches the preceding output with separate fresh data. **Observed:** both complete file pairs matched, including lengths. Only the stage1-only path uses a Python serialization adapter. **Open:** no native compiler replacement or proof of the RV64/QEMU/host execution chain. |
| 10 | Lean only as checker, no `sorry` or custom axioms | **Observed:** the default build passed without Lean or Lake on `PATH`. The `BootstrapAudit.lean` roots and three separate roots below passed transitive `collectAxioms` checks allowing only `propext`, `Classical.choice`, `Quot.sound`, excluding `sorryAx`. **Open:** Lean still generates the native seed and reference artifacts. The audit covers those roots, not every repository declaration or executable. |

## Reproduce from the repository root

Bash, Python 3, GNU coreutils, `cmp`, QEMU RV64 and the repository Lake toolchain
are required. The run used scratch `m1.4AneV1tV` under `$JCODE_SCRATCH_DIR`.
Starting HEAD was `1d0298bb5838bf49ee5eff7f5f00567e439a620d` with local changes,
not a pristine checkout. Relevant working tree SHA-256 values:

```text
a5d40c1e6824455627c772cd5d29cea7590c311872c7f6c0e2a4e9381c5da00d  scripts/bootstrap.sh
574898fc7354bc8db7f05dd153e35c2b43a04998f0ba65a0f7004aac506020f0  FormLang/Stage2/Bootstrap.lean
54550db9de783d9861f09c9c3a810429971a9b668fd79e131063a84580800b57  bootstrap/seed.elf
```

```bash
set -eo pipefail
D=$(mktemp -d "$JCODE_SCRATCH_DIR/m1.XXXXXXXX")
scripts/bootstrap.sh --check-reference "$D/out" 2>&1 | tee "$D/gate.log" | tail -32
out=$D/out
cmp "$out/compiler2.bin" "$out/compiler3.bin"
cmp "$out/stage2.bin" "$out/stage3.bin"
cmp "$out/stage3.bin" "$out"/reference.*/expected.bin
cmp "$out/compiler3.bin" "$out"/reference.*/compiler.bin
grep -c '^M1:' "$D/gate.log"
lake env lean scripts/m1-acceptance.lean
```

Gate, independent comparisons and supplemental Lean check exited 0. The gate
also matched the seed, both printed sources and serialization against Lake,
checked both pinned digests, and ran the Lean source interpreter (1,692 words).
Both runners compiled the distinct literal probes 41 and 42 correctly and
rejected opcode 255 at PC 0. `Stage2/Main.lean` checks printed round trips
by comparing serializations, not by proving parser equality for all programs.

| Output | Bytes | Form steps to emit | SHA-256 |
|---|---:|---:|---|
| `compiler2.bin` = `compiler3.bin` | 24,544 | RV64 seed, then 559,958 | `9b766a170d480c59f12d1dbc9055c8043c6c5be44d3ebb8cf1711806fbd45012` |
| `stage1.ser` | 17,376 | host adapter | `dc0b3179b48ddf77dd6481b672252e972b1fe548a4cf03eae2dd78b835ff11f9` |
| `stage2.bin` = `stage3.bin` | 13,536 | 288,812 then 111,475 | `31a92a617c7a7eae9914089a7f78413637a426557316572b77ca6924e3b43dff` |

The supplemental check is **not** part of `bootstrap.sh`. It lifts the
source-level results to `StepsF` for an instruction store containing the
stage-0 image at `OUT`, not only for self-input. Form uses natural numbers
and separate instruction/data stores. This is not a proof about Python.

Default build with restricted tool search path (also exited 0):

```bash
Q=${QEMU:-$(command -v qemu-system-riscv64 || echo ~/.local/qemu-rv/usr/bin/qemu-system-riscv64)}
mkdir "$D/bin"
for t in bash dirname mkdir mktemp python3 seq grep sleep cp sed tr cat sha256sum cmp mv rm; do
  ln -s "$(type -P "$t")" "$D/bin/$t"
done
env -i HOME="$HOME" PATH="$D/bin" QEMU="$Q" scripts/bootstrap.sh "$D/plain"
cmp "$D/plain/compiler3.bin" "$D/out/compiler3.bin"
cmp "$D/plain/stage3.bin" "$D/out/stage3.bin"
```

## Reproducible open boundary, separate from the passing gate

```bash
printf 'A 0\n' | python3 scripts/bootstrap-rebuild.py --text "$out/compiler3.bin" /dev/stdin "$D/empty.bin"
```

Observed exit 1, `ValueError: invalid output cursor`. `M1Acceptance.emptyAssembly`
checks that the reference parses this as `.asm []` and emits zero words.
The correct end is `OUT`, but `execute` requires `OUT < end`. A host fix must
handle a legitimate empty image without treating an absent cursor as success.
The gate and runner were not changed for this audit.

### Follow-up: empty output fixed

The runner now accepts an explicitly reported `end = OUT`, while an absent
cursor remains an error. The serialized-source adapter accepts `A n` nodes
with exactly `4*n` instruction words. Both runner modes now compile `A 0`
and `S A 0 A 0` to empty output in the normal bootstrap controls. A compiler
that returns without setting the cursor is rejected. The full
`scripts/bootstrap.sh --check-reference` gate passed with these new controls.
This resolves the concrete host bug, not the other original M1 gaps above.
