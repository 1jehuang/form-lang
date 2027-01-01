# RV64 payloads and retirement counts

## Checked Sys ADD

From a trusted checkout on Linux x86-64, check the general result and
build [ReflectedSys.form](../FormLang/ReflectedSys.form) to fresh paths:

```sh
./form --check FormLang/SysRetire.form
./form --kind elf FormLang/ReflectedSys.form add.elf
./form --kind rows FormLang/ReflectedSys.form add.bin
```

The program doubles r0 into r1. Before publication it checks three
[live quotations](FORM-COMPILER.md#image-reflection):

```text
@source   P 1 0 0                    (seven bytes)
@image    (1, 1, 0, 0)               (one Form row)
@payload  33 83 52 00  73 00 00 00   (ADD x6,x5,x5 then ECALL)
```

`add_retire` checks the parse, row and both little-endian reads.
[RvTwice](../FormLang/RvTwice.form) constructs placement, capacity,
evaluation and a matching stopped run with **one retirement**. Form r0
maps to x5, not x0. Besides radix 256, `SysThreshold`, `RvDouble`,
a natural base and synchronized states, `RvAddOk` requires defined reads
and a sum below 2^64. The largest such input is `2^63 - 1`.

With Python 3 and QEMU RISC-V system emulation, run
`python3 scripts/test-reflected-copy.py`. It compares both compilers'
ELFs, checks all five prefix pages and observes loaded bytes and registers
for ADD and copy. Replacing ADD with an equally long shift giving the same
result must fail at `add_bytes` and preserve the destination.

## Layout

One little-endian cell is four bytes. For `n` payload cells the file is
`0x5000 + 4*n` bytes. The single load segment skips the first page, has
file and memory size `0x4000 + 4*n` and loads at entry `0x80000000`.

| File byte offset | Contents |
|---|---|
| `0x0000` | 30 ELF header cells, zero padded to one page |
| `0x1000` | 60 boot instructions, zero padded to half a page |
| `0x1800` | 200 handler instructions, zero padded to half a page |
| `0x2000` | Root table, nonzero entries 1 and 2 |
| `0x3000` | Middle table, pointer at 0 and 63 large pages |
| `0x4000` | Leaf table, UART at 8, data resumes at 9 |
| `0x5000` | Lowered payload through final ECALL (`73 00 00 00`) |

At byte radix 256, `elf_guard_exact` accepts exactly `1 <= n <= 241664`,
**including** ECALL. Given `RvLowerA d src c` and the upper bound,
[elf_reference](../FormLang/ElfReference.form) constructs the boot region
and native image. `ElfReload` covers byte packing, sizes, alignment and
readback. `ElfRvFetch` equates reads at cell `5120 + p` with the encoded
word graph at payload slot `p` in both directions.

## Mixed RV64 payloads

The [native Form check](MACHINE-PROOFS.md#native-mixed-rv64-payloads)
proves mixed scalar/vector translation against the compiler's actual
`@image` and `@payload`. This is not an ELF authorization: normal ELF
publication requires a scalar image.

## Scalar RV64

To check a concrete row stream against the code in its file, see the
[native Form driver](MACHINE-PROOFS.md#native-scalar-rv64). Its word-level
execution proof includes wraparound and code preservation, and starts at
payload entry. The following source result uses natural-number arithmetic
and correspondingly stronger bounds.

[rv_compile_execute](../FormLang/RvExecute.form) starts with `Eval a s v x`.
For an `Image` and terminating `MRun`, use `rv_execute` directly. Supply:

* `RvAdmission`: exact doubling (`RvDouble`), natural `gp` and modulus `w`
  (`2^64` for RV64). `RvPlace` maps register indices 0 through 26 to x5
  through x31 and resolves control targets in range using the same start
  table from zero to `rvLength body`.
* `RvSafeAt` within admission: [numeric safety](../FormLang/RvSafe.form)
  at every reachable prefix for each installed expansion. Check immediate
  digits and sign extension, in-range operands, nonoverflowing addition,
  load/store values and scaled addresses below `w`.
* `RvSync gp s t`: x0 is zero, x3 is `gp`, register reads agree and
  Form word `i` corresponds to memory at `gp + 8*i`.

The run fetches encoded words from slot zero to `rvLength body` and
returns a synchronized state and exact retirement tally.

Lean's separate [compile_faithful](../FormLang/Stage2/NativeTranslation.lean)
proves layout for the modeled scalar guest given valid input, parsing,
word fit, lowering and space. Each record occupies one to eight RV64 words
in order, even when skipped. Saturating subtraction takes four. This does
not cover [SIMD patches](FORM-COMPILER.md#integer-simd) or count execution.

## Execution after reload

[elf_compile_execute](../FormLang/ElfExec.form) adds radix 256 and the cap
on `rvText body`, constructing a reference file from the same placement.
The checked [handoff](../FormLang/HandoffReboot.form) uses recorded
metadata and modeled staging effects. Success gives the pinned bytes and
reload. Failure preserves the prior file without claiming it runs.

The same final state and count work for the reference and **every**
`HandoffElf` reload of that boot and text. `elfExecStep` reads four bytes
from the consumer's file, decodes and applies `rvMachine`. At `rvLength body`
the only emitted interpretation is ECALL and no step is possible. This
proves existence of a matching run, not deterministic decoding elsewhere.

## Retirement counts

[sys_retire](../FormLang/SysRetire.form) takes radix 256, `SysThreshold q`,
`SysCodes s` and [SysChecked](FORM-COMPILER.md#checked-sys). It returns a
complete parse, numeral fit and `ElfRetire` with modulus `sysLimit q = 2^64`.
Parsing **does not** supply termination, admission, synchronization or capacity.

`RvTally` retains the Form cost vector and charges each executed expansion
its installed width on each visit. Skipped cells cost nothing. Count from
payload word PC 0. **ECALL is fetched, not retired.**

[rv_observed_iff](../FormLang/RvRealize.form) equates stopped runs with
finite stopped observations at the same PC, state and normal retirement
count. Every implementation can realize that result, even with hidden
state and arbitrary delays, provided:

1. `RvSilent`: idle steps preserve PC and observed state.
2. `RvProjects`: every retirement follows an architectural edge.
3. `RvResponds`: each architectural successor has a finite realization
   with one retirement and the same next PC and observation.

Stopping means **no finite extension** can retire again. There is no
fairness, cycle or optimality guarantee. These Form proofs do not verify
[host](FORM-HOST.md) quotation or filesystem operations, arbitrary ELFs,
boot execution, physical mapping, trap delivery or processor conformance.

```sh
for m in Rv64 RvExecute ElfGuard ElfReference ElfExec ElfRetire; do
  ./form --check "FormLang/$m.form" || exit 1
done
```
