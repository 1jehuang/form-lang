# Executing the compiled payload from a reference ELF

`FormLang/ElfExec.form` is the entry point. `elf_compile_execute` links
`rv_compile_execute` to `handoff_reboot` and the reference ELF constructor.
The source of each machine fetch is the consumer's file, not an instruction
list saved by the compiler.

## Contract

For `src = compileStmt a` the inputs are:

* `EqN r h256` (byte radix) and `Eval a s v x`.
* `RvAdmission d w gp src s start body` and `RvSync gp s t`. These are
  exactly the placement, numeric safety and initial machine-state
  obligations of [scalar execution](FORM-RV64.md). In particular, a
  natural `w` alone does not specify the RV64 modulus.
* `LeN (rvLength (rvText body)) (elfMax r)`. The cap includes the appended
  ECALL. `elf_exec_layout` derives positivity and `RvLowerA` from that very
  placement. No other successful lowering, writer output, byte equality,
  or execution is an input.

Eliminate `ElfExecution` to obtain a natural `n`, final machine state `u`,
`RvTally` for the evaluated source path with count `n`, `RvSync gp v u`,
and `ElfExecRef`. Eliminate the latter to get the reference boot region,
generated file `ref`, `HandoffElf` load, `HandoffRun`, the stopped trace
on `ref`, and a function from **any** consumer `HandoffElf` load for this
boot and text to the stopped trace on that file. The count and state are
chosen before the file quantifier. After a successful checked publication,
`HandoffMatch` supplies the load on the observed output. On failure the
handoff theorem preserves the prior file, not a claim that it runs.

`ElfExecTrace` is a literal `rvRuns` from payload slot zero in `t` to
`rvLength body` in `u` with exactly `n` retirements, plus `ElfExecStop`:
the encoded ECALL is fetched there and no next machine edge exists. The
ECALL itself is not retired. This is neither a count of file words nor a
hardware cycle bound.

[SysRetire and ElfRetire](FORM-RETIRE.md) connect these same file reads
to a complete Sys parse, the exact 64-bit modulus and implementation
traces with hidden state and arbitrary finite delays.

## Why the read is enough

1. `elfExecRead r file p` uses `ElfAt` at `hShell r + p` of `elfRead32 r
   file`, the independent four-octet little-endian fold. `elfExecImage`
   relates that number to an `RvEmitted` tuple by `elfRaw d`. Neither the
   chunk nor its fetch graph is a parameter. `elfExecStep` uses `rvStepW`,
   so the tuple goes through `rvDecode` and the actual `rvMachine` action.
2. `elf_exec_readback` projects `ElfRvFetch` from the load. Its forward
   encoding-to-file implication and the flat layout give `elf_exec_fetch`.
   `elf_exec_lift` maps every edge, keeping PCs, states and retirement
   index. `elf_exec_transfer` specializes this to the scalar word machine.
3. A witnessed terminal fetch would not exclude a different next edge.
   `elf_exec_last` uses the file-to-encoding implication and the unique
   tail cell to force every numeric read there to `0x73`. `elf_exec_fields`
   proves a nonzero upper field would give at least `0x80`. For a zero
   upper field the low opcode must be `0x73`. `elf_exec_class` eliminates
   every encodable case: the other opcodes are smaller, and SFENCE shares
   the opcode but has two upper bits set. Thus **all** emitted preimages
   there are the ECALL tuple, whose decoded machine action is impossible.

The numeric inverse is relational. The proof does not assume or establish
unique inverse decoding of every nonterminal number, determinism of all
traces, or execution of header and boot code. It proves existence of the
specified payload run and universal absence of a successor at its end.
The model does not execute OS file operations or establish that a real
loader starts the CPU in `t`.

## Scoped checks

Use `./form --check FormLang/NAME.form`. For each negative control, copy
its complete import closure into private scratch as sibling files, check
that copy unchanged, then change just the indicated occurrence. Require
exit 1 at the named declaration rather than an import or syntax failure.

| Root | Mutation | Rejected declaration |
| --- | --- | --- |
| ElfExecBits | Reverse `LtN ex73 ex80` | `elf_exec_small` |
| ElfExecClass | Change the SFENCE upper sum from `h2` to `h1` | `elf_exec_sfence` |
| ElfExecFetch | Replace payload slot `p` with `succN p` in `elfExecRead` | `elf_exec_fetch` |
| ElfExecFetch | Require SFENCE instead of ECALL in `ElfExecStop` | `elf_exec_stop` |
| ElfExecLayout | Supply `rvText body` instead of `body` to the lowering witness | `elf_exec_layout` |
| ElfExecRef | Use `ref` instead of `file` in the consumer application of `use` | `elf_exec_build` |
| ElfExecTrace | Replace only the `rvRuns` index `n` by `succN n` in `ElfExecTrace` | `elf_exec_transfer` |
| ElfExec | Use `succN n` instead of `n` only in the trace in `ElfExecution` | `elf_compile_execute` |
| ElfExec | Stop at `rvLength (rvText body)` instead of `rvLength body` in `ElfExecution` | `elf_compile_execute` |

The [shipping host](FORM-HOST.md) checked all seven roots, including the
full endpoint (93 modules, 630,302 source bytes at `25caaee`). The independent
RV64 checker also accepted `ElfExec.form`. The 768 KiB aggregate frame and
[declaration-boundary collection](FORM-TERM-HEAP.md) let these imports fit
without new proof rules, axioms or extra reduction fuel for collection.
