# Form development kit for Linux x86-64

Run the examples from the unpacked directory on a trusted Linux machine.
The static `form` executable, compiler sources, proof library, example
programs and bootstrap seeds are included. There is no installation or
download step. These commands need no Lean, Python, system compiler,
QEMU, package manager or Git checkout.

## Check and compile

```sh
./form --check examples/mixed.form
./form --kind form examples/double.form double.bin
./form examples/double.form double.elf
```

The first command checks declarations without writing a file. The other
commands check all declared proofs before emitting **Form ISA words** and a
**bare-metal RV64 ELF** respectively. Neither output is a Linux application.
Compiling a program with no declarations proves nothing about the program.
Use a new output name: successful builds can replace files.

Save the following as `sum.form` and run `./form --check sum.form`:

```text
registers left right total
total = left + right
theorem sum : out2 = in1 + in0 by affine
```

Register numbers start at zero. The arithmetic checker proves the equality
for all initial register values, modulo 2^64. Try changing the assignment
to `total = left + left`. The theorem should now fail. This proof rule
accepts only immediate loads and additions. `examples/mixed.form` also
contains a logical proof and a dependent function definition.

## Work with proof modules

```sh
./form --check FormLang/Equality.form
./form --check FormLang/Chain.form
./form --kind form FormLang/ReflectedCopy.form copy.bin
./form FormLang/ReflectedSys.form add.elf
```

An `import Name` at the top of a file imports definitions and term proofs
from `Name.form` in the same directory. No compiled proof cache is needed.
In a proof-only module, a simple dependent theorem looks like this:

```text
theorem keep : forall (P : Prop), P -> P
  by term fun (P : Prop) (h : P) => h
```

A theorem about abstract propositions is not a claim about emitted code.
`ReflectedCopy.form` checks the normalized program (`@source`), all eight
Form instruction fields (`@image`) and all 12 RV64 bytes including ECALL
(`@payload`). It proves agreement of the copy results, even after modeled
publication and readback. Run `./form FormLang/ReflectedCopy.form copy.elf`
to emit the ELF instead. Change `dst = src` to `dst = dst` in a scratch copy
beside its imports to see the stale proof rejected. Two normal retirements
in the stated machine model do not imply two cycles on a real processor.

`ReflectedSys.form` checks `P 1 0 0`. It requires an ADD with the same
source register twice, not a shift by one. The proof checks all eight
payload bytes including ECALL, but counts only one normal retirement.
It needs synchronized initial states and an input whose double fits.

## Reproduce this kit's compiler

```sh
./form --audit
./form --bootstrap build
./build/form3 --check examples/mixed.form
./build/form3 --check FormLang/BootBuild.form
./build/form3 --check FormLang/ElfExec.form
./build/form3 --check FormLang/SysRetire.form
```

Use a fresh name for `build`. Bootstrap requires procfs and permission to
execute locally created files. It checks the pinned compiler against two
rebuilt Linux generations, the register assembler and the RV64 and Form ISA
fixed points. The audit checks every top-level `FormLang/*.form` root and
its imports. `BootBuild` proves that Stage1 can compile itself and that the
result can compile admitted Sys text on the Form word machine. `ElfExec`
proves a separate scalar execution result after ELF reload, subject to
layout, capacity, arithmetic and initial-state conditions. `SysRetire`
connects the character validator to this result and to implementations
that preserve observations on delays, project each retirement and can
realize each allowed architectural step. None of these checks
proves the seed trustworthy, the kernel sound or every reference theorem
migrated.

## Try the registered toy certificate

The first command creates the two-byte example. The second checks the
sealed proof in Form and writes a replayable archive without external tools.

```sh
printf '\001\000' > toy.bin
PATH='' ./form --publish toy.bin toy.zip --profile demo-copy/toy-v6/exact-scope --certificate ReleaseWitness.demoLiteral
```

This certificate applies **only** to the toy model, not to development
images or actual hardware. `--check-release` with `--evidence` records a
check, not a certified publication. Independent Lean witnesses and
`--check-runtime` need the full repository and its reference toolchain.

See `REVISION` for the source commit and `LICENSE` for terms. A digest
shipped alongside a binary is a consistency check, not authentication.
