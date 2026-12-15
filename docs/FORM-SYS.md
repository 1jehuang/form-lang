# Checked Sys text frontend in Form

`SysSource.sys_source_iff` proves that the character validator succeeds
**if and only if** the reference lexer and complete parser succeed and
all numeral tokens are smaller than 2^64. `SysOutput.sys_write_exact`
identifies the emitted words and exclusive end cursor with the statement
compiler's `ser`. `SysBridge.sys_checked_build` uses that result to connect
accepted text to a compiler satisfying `CompilerSpec`.
[SysRetire](FORM-RETIRE.md) connects the same character check to a
64-bit scalar ELF, its reloads and corresponding retirement traces.

These are native `by term` proofs, not calls to Lean. Check the main roots
and their imports individually from the checkout root:

```sh
for m in SysParseN SysSource SysOutput SysCompileText SysBridge SysAdmission SysExamples SysRetire; do
  ./form --check "FormLang/$m.form" || exit 1
done
```

## Input and grammar

`SysSource` is a fold of character codes. `SysCodes s` says it was built
from `sysStop` and `sysByte c` with `IsCount c` at each step. This rules
out exotic Church folds, **not** bad syntax. The core recognition theorem
is about finite sequences of natural codes. Framing as a bounded sequence
of nonzero bytes is a separate check below.

`SysAlphabet` classifies codes by a ten-column rotating selector and a
saturating row selector. The table gives digits at 48 through 57 and
keywords at 65, 70, 73, 76, 77, 80, 82, 83, 84, 87. Other codes are gaps,
including lowercase letters. `sys_class_total` proves every generated code
selects a gap, an in-range digit or a known keyword. The input to this
model is the **Sys payload**, not a file containing imports, named
statements, comments and theorems. In particular `bootstrap/module.form`
can reject bytes the modeled lexer treats as gaps. No CLI acceptance claim
follows for arbitrary files.

`sysLex` in `SysLex.form` is the reference fold, observed by an arbitrary
token predicate. Adjacent digits accumulate by `10*a+d`. Leading zeros are
allowed. A non-digit flushes a pending number **before** emitting any
keyword, and EOF also flushes. `sys_lex_total`, `sys_lex_exact` and
`sys_lex_stream` construct its graph, prove agreement for every observation
and give ordinary token constructor evidence. The lexer itself imposes
neither a numeric bound nor a grammar check.

| Prefix | Parsed statement |
| --- | --- |
| `S a b` | sequence of two statements |
| `I r a b` | if register `r` is zero then `a`, otherwise `b` |
| `W r a` | while register `r` is nonzero, execute `a` |
| `A n` followed by `4*n` numerals | raw assembly of `n` records, including `A 0` |
| `L d n`, `R d a`, `T a v` | load immediate, load word, store word |
| `P d a b`, `M d a b` | addition, saturating subtraction |
| `F` | fence |

`SysParse t a r` is the inductive success graph with an explicit unused
suffix. A complete parse leaves `sysNil`. `SysParseN` models the recursion
fuel of `Front/Syntax.lean`: zero cannot succeed, and two children receive
the same predecessor but different suffixes. `sys_progress` proves strict
consumption even for `A 0`. `sys_length_fuel_iff` proves the fuel-erased
text parse `SysParseText s a` equivalent to the one using exactly the
lexed token count. This is a correspondence between two Form relations,
not a cross-kernel proof about a Lean function or a claim of AST uniqueness.

`SysRaw` consumes four numerals per record, not a byte count. `SysRound`
requires a concrete `WireInstr i` and equality between `encode i` and the
input record. `sys_round_decode` gives the actual decoder observation.
`SysCanonical` and `sysTest` capture the required zero padding, opcodes
0 through 9, width tags 0 through 2 and signs 0 or 1. Negative magnitudes
must be positive, so a negative zero branch or jump fails even if an
unchecked decoder would ignore a field. `sys_raw_length` proves the
instruction count and the exact number of tokens consumed.

## Validation and overflow

The independent token validator `sysRun` tracks open statement slots,
outstanding operands, a raw header or the fields of a partially read record.
`sys_slots_iff` characterizes the suffix for any generated slot count.
`sys_validation`, `sys_rejection` and `sys_decide` give the complete
one-slot result in both directions, including malformed inputs. A negative
result is a function from acceptance to `VoidP`, not missing proof search.

`sysScan` in `SysScan.form` consumes classified characters directly. It
checks every digit before accumulation and composes token actions without
consulting the reference parser. For the constant `q = 1844674407370955161`
its digit guard is:

* digit 0 through 5: `a <= q`,
* digit 6 through 9: `a < q`.

`SysThreshold q` means `IsCount q` and `PowTwo sys64 (10*q+6)`, using the
ISA power graph. This is not an assumed overflow law. `sys_radix` starts
at `16 = 10*1+6` and appends hexadecimal 9 to the quotient at each step:
`16*(10*q+6) = 10*(16*q+9)+6`. Fifteen steps give 64 bits.
`sys_threshold` constructs the witness given the checked `sys_nat15`
induction evidence. `sys_threshold_unique` proves uniqueness. Likewise
`sys_max_exists` uses `sys_nat17` for the source cap. The proofs leave
large values under binders to avoid normalizing closed unary powers of two.

`SysWord v` means `v < m` for every ISA witness `PowTwo sys64 m`.
`sys_digit_safe` and `sys_digit_guard` prove equivalence to the guard for
generated accumulators and decimal digits. `sys_intermediate` bounds each
partial multiple up to ten, including the three doublings and their sum.
`sys_overflow` rules out repair by **any** suffix. Thus completed numeral
fit is sufficient, including with arbitrarily many leading zeros.

For `SysThreshold q` and `SysCodes s`, `sys_dec_source` decides
`SysChecked q s`. `sys_source_iff` and `sys_source_rejection` relate it to
`SysReference s`, the conjunction of a complete parse and `SysInRange s`.
`sys_checked_parse` returns an actual statement witness with both facts.
There is no well-formedness, length, syntax, output-space or machine-run
premise in this comparison.

## Serialization, bounds and compilation

* `SysPrint` emits prefix tags in **source** order, not the compiler's
  branch layout. Its six operand/padding states distinguish `L/R/T` with a
  final zero from `P/M` without one. `sys_print_raw` preserves every raw
  field. `sys_tok_run_parse` retains the exact suffix continuation.
* `sys_fin_lex_parse` equates the fused character emitter with `ser a`
  followed by the ready state for **every** address/value observation,
  base and exit continuation. `sys_write_exact` specializes to `Reads`:
  `SysWrites s m p end` is equivalent to `At m p (ser a)` and
  `end = p + wordLen (ser a)` for a generated source parsed as `a`.
  No emitter predicate is used to define successful parsing.
* For a parsed source of length `N`, `sys_lex_length`, `sys_text_bounds`
  and `sys_image_length` bound tokens, work potential (including pending
  jumps) and compiled instructions by `N`, serialization by `5*N` words
  and assembled output by `4*N` words. `sys_parse_bounds` retains the
  unspent suffix in the token-level version. These are size bounds, not
  cycle counts or an allocation/stack safety theorem for a native process.
* `SysAdmit q s` adds `SysBytes` (each payload value 1 through 255) and
  `SysShort` (`N <= 2^17`, excluding the NUL terminator) to `SysChecked`.
  `sys_dec_admit` decides the conjunction given exact threshold and cap
  witnesses. `sys_serialized_words` needs only parsing and numeral fit.
  `sys_image_words` additionally uses the length bound to include generated
  branch and jump distances. `sys_admitted_image` packages the statement,
  size bounds and all word ranges, including unexecuted arms.
* `sys_text_wire` and `sys_text_packed` derive the compiler syntax and
  packed image from a parse. `sys_text_binary` transfers a given `Eval`
  to `BinaryRun` on `loadImg` at any generated base with the same final
  state and cost vector. No `CompilerSpec` is needed for this direct path.
* `sys_checked_build` instead takes `CompilerSpec src dst p`, `IsCount src`,
  the threshold, source evidence and successful validation. For arbitrary
  initial register and memory graphs, `sys_allocate_ser` constructs a
  matching input by exact word updates. `WritesS` preserves prior exact
  reads outside the written interval. The theorem provides a build `Eval`
  of `p`, exact `OutputAt` and `Executes` using **that build's memory**.
  Execution transfer requires an application `Eval`, not a termination
  claim. Build cost is separate from application cost.

These contracts use the [Form compiler model](FORM-COMPILER.md) with
unbounded natural arithmetic. [Stage1](FORM-STAGE1.md) proves `CompilerSpec`
for a particular compiler. [BootBuild](FORM-SELFHOST.md) combines that proof
with the Sys contracts and uses the self-built image for admitted clients.
This does not show that raw jumps or register numbers are suitable for
RV64, or that the actual guest validator, input loader,
[Linux host](FORM-HOST.md), file publication or hardware implements the
folds. They do not model in-place parsing, speculation, or a machine trace
of first-error termination. The checked serialization buffer is a memory
witness, not an execution proof of the native frontend.

## Controls

`SysExamples.form` parses the ASCII payload `L01,42` and checks the exact
words `0 0 1 42 0` and final cursor `5`. It rejects `L12` (one merged
operand), `FF` and lowercase `f` as complete programs, and distinguishes
`2^64-1` from `2^64` at the last digit. `SysMalformed.form` includes
truncation, trailing input, interrupted operands, invalid padding, widths,
opcodes and negative-zero cases, plus valid neighbors.

For a negative control, copy `SysExamples.form` and its sibling dependencies
into an isolated directory. In a fresh sibling file try the following
**intentionally false** assertion. The check should fail at `wrong_digit`,
not at an import. Replacing `w6` by `w5` makes it check.

```text
import SysExamples
theorem wrong_digit : forall (q : Count), SysThreshold q -> SysWord (sysDecimal q w6)
  by term sys_max_literal
```
