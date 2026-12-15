# Checked Sys text, published ELF and retirement counts

Run the native checker from the repository root. The first command checks
an implication for all accepted Sys sources. The second compiles a real
program and checks its source, Form image and RV64 payload **before**
replacing the destination.

```sh
./form --check FormLang/SysRetire.form
./form FormLang/ReflectedSys.form add.elf
./form --kind form FormLang/ReflectedSys.form add.bin
```

## Why a repeated operand is a useful test

The whole program in [ReflectedSys.form](../FormLang/ReflectedSys.form)
is `P 1 0 0`. It means `r1 = r0 + r0`. A shift could produce the same
numeric result with the same number of instructions. Neither fact would
make it the requested translation. The proof therefore compares all of
these observations from the same invocation:

| Observation | Required value |
| --- | --- |
| `@source` | The seven bytes of `P 1 0 0`, after separating imports and proofs |
| `@image` | One ordered Form record `(1, 1, 0, 0)`, the encoding of `addI w1 zeroN zeroN` |
| `@payload` | Exactly `33 83 52 00 73 00 00 00` from file offset `0x5000` through EOF |
| Little-endian reads | `ADD x6,x5,x5`, then `ECALL` |
| Normal retirement count | One, with the terminal ECALL fetched but not retired |

`add_retire` proves `AddChecked`. Its continuation receives the source
byte equality, generated characters, successful digit and grammar checks,
complete parse as the particular ADD, record equality, payload equality,
length, both word reads and `TwiceReport`. The same `twiceOp` occurs in the
parse, Form record and evaluation. The same `twiceAdd` occurs in the
payload read and in the placed body. This is a direct proof for this
source, not an inference that an unspecified successful parse returned
this statement.

[RvTwice.form](../FormLang/RvTwice.form) constructs the register homes,
unit layout, safe placement, two-cell capacity proof and source evaluation.
[RvSingle.form](../FormLang/RvSingle.form) proves that a reachable fetch in
this one-cell source can only be at entry, then proves the exact tally by
induction. The result is a reference ELF, a checked handoff and a matching
stopped observation for the reference and every accepted consumer file.
Its machine state agrees with the source ADD result. It does not take a
layout, execution, file or count as an input.

The radix must be 256. `SysThreshold q` fixes `sysLimit q` at 2^64,
`RvDouble d` specifies the arithmetic used to read fields, and `gp` is a
natural address. `RvSync` relates initial states. `RvAddOk` requires
well-defined reads and in-range operands and sum. Here both reads are of
Form slot 0 (physical x5, **not** the hardwired zero). The largest ordinary
input meeting the sum bound is 2^63 - 1. The theorem does not silently
identify overflowing machine addition with natural addition.

## What generalizes to other Sys programs

[SysRetire.form](../FormLang/SysRetire.form) exports `sys_retire`. Given
radix 256, the decimal threshold, `SysCodes s` and `SysChecked q s`, it
returns a statement `a` with a complete `SysParseText s a`, `SysInRange s`,
the 64-bit modulus proof and `ElfRetire r (sysLimit q) a`. The
[character scanner](FORM-SYS.md) runs on the Sys payload. It is not a
proof of CLI file framing, import lookup or arbitrary named source.

For each terminating evaluation `Eval a s v x`, supply the
[placement and numeric safety contract](FORM-RV64.md) for that statement,
initial synchronization and capacity including the sentinel. These are
substantive obligations, not consequences of parsing. [ElfRetire.form](../FormLang/ElfRetire.form)
then gives a natural retirement count `n` and state `u`. The source tally
retains the original cost vector `x` and charges each executed expansion
its installed width. A loop pays for repeated executions. A jump does not
pay for the cells skipped. `RvSync gp v u` relates the final states.

The file and [reload result](FORM-ELF-EXEC.md) use this very placement.
`elf_map` preserves the reference boot, constructed file and handoff while
strengthening the trace result. Fetch comes from the consumer's file, not
an oracle for what the compiler intended. The same `n` and `u` work for
every accepted reload and every implementation satisfying the conditions
below. Existence of the matching run is proved, not general determinism
of every possible numeric decode. This theorem does not turn the reference
file into evidence of what an arbitrary running host actually wrote.

## What an implementation must satisfy

The metric is **normal retirements**, starting at payload word PC 0.
[RvRetire.form](../FormLang/RvRetire.form) permits any hidden state, an
observation function, idle transitions and retiring transitions. A finite
trace may contain arbitrarily many idle transitions. For each file, the
architectural edge is `elfExecStep` on that file with `rvMachine`. There
are three explicit local obligations:

1. `RvSilent`: idle steps preserve PC and observed state.
2. `RvProjects`: every retirement projects to an architectural edge.
3. `RvResponds`: each architectural successor has some finite realization
   with one retirement, the same next PC and the same observed state.

[rv_observed_iff](../FormLang/RvRealize.form) proves both directions:
the stopped architectural observations equal the finite implementation
observations from which **no finite extension** can retire again. This
is indexed by initial state, endpoint PC, endpoint observation and exact
count. A pause while another retirement is possible is not a stop.
The [named copy](FORM-COMPILER.md#image-reflection) separately proves
uniqueness of every maximal result for its byte decoder. There, a weaker
response condition requiring just some possible next retirement suffices.

There is no fairness or cycle assumption. A device might delay forever.
The theorem does not prove that a physical chip implements these relations,
that the loader establishes the initial state, or that the checker quotes
the intended buffers. It is not an optimality result over competing code.

## Independent observations and negative controls

At `4e94a54` the standalone Linux checker and the explicit RV64 seed both
accepted `SysRetire` (119 modules, 763,783 bytes) and `ReflectedSys` (122
modules, 777,247 bytes). These fit the ordinary 768 KiB aggregate limit.
The two compilers produced identical 20,488-byte ADD executables and
identical 20,492-byte named-copy executables.

* `python3 scripts/check-lean-free.py` uses an empty PATH for the kit,
  checks the reverse scanner/ELF import order on the rebuilt host, and
  requires an off-by-one observation and an ADD count of two to fail at
  their proof declarations. The latter must leave the prior file intact.
* `python3 scripts/test-reflected-copy.py` compares complete host and RV64
  images including the five-page prefix, then inspects the loaded bytes
  and all 32 registers at each suffix PC in QEMU. It checks both cold and
  primed runs. Priming changes the preceding program, not the observed
  suffix. Replacing the ADD with the same-size `SLLI x6,x5,1` at the
  candidate boundary must fail at `add_bytes` without replacing the file.
* The normal checker also rejected isolated private changes to the
  source statement and modulus at `sys_retire`, to a file trace count at
  `elf_exec_transfer`, and to an observation count at `rv_report`.
  These are checks of specific proof terms, not proofs of the checker.
