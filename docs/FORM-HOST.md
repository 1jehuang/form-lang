# The Linux Form host

Start at a trusted checkout root on Linux x86-64. `form` is a static ELF
built from `bootstrap/*.form` and `bootstrap/host.txt`. It takes no data
from a compiler cache and needs no interpreter, shell, QEMU, C toolchain,
Python, Lean or `PATH` command for these operations:

```sh
./form --help
./form examples/double.form double.elf
./form examples/simd.form simd.elf
./form --kind form examples/double.form double.bin
./form --kind serialized bootstrap/stage1.form stage1.ser
./form --check FormLang/BootBuild.form
./form --check FormLang/ElfExec.form
./form --audit
./form --rebuild form.next --reference form
./form --bootstrap fresh-directory
```

The host runs on Linux, not RV64. Its **outputs** are a bootable RV64 ELF,
a sequence of four-word Form instructions or serialized prefix words, not
Linux user programs. Words on disk are little-endian. Compiling never runs
the user's program. `--reference FILE` requires equality of length and every
byte before replacing an output. Only the dedicated bootstrap command runs
a newly generated host, and only after comparing the entire executable to
the running image and checking `bootstrap/form.sha256`.

## What is in the seed

`linux.form` generates the executable header, entry stub, checked RAM
accesses, direct Linux system-call/packing ports and a table of internal
modules. The module slots correspond to rows 407 through 463 of `host.txt`
(IDs 7 through 63). The current sources occupy IDs 7 through 39. Compiler,
assembler, resolver, parsers and checkers (7 through 19) see their own
resettable 128 MiB guest arena, not the host command port. The trusted
driver and helpers start at 20. They can access both arenas and Linux.
This is a trust split for a fixed set of reviewed components, not a
sandbox for arbitrary toolchain sources.

`driver.form` and `compile.form` implement the CLI. `imports.form` requests
missing sibling modules in batches and constructs an ordered, cycle-checked
closure. `module.form` separates the program and mandatory proof jobs.
For [named vector programs](FORM-COMPILER.md#integer-simd), `simd.form`
(host module 37) consumes the register assembler's plan and the scalar
compiler's relocation table, ISA and payload. It finalizes both the RVV
payload and the Form rows before any proofs or file publication. It shares
the host arena and is trusted like `compile.form`. The reference adapter
runs the same pass compiled for RV64, without executing the Linux seed.
`proofs.form` validates frame counts and limits and clears the guest between
parser and checker. Explicit declarations share one ordered environment.
Logic and affine jobs have separate checks. Proof syntax is erased before
code generation. The trusted kernel checks explicit terms, not precomputed
normalization or equality judgments. Its resource limits include:

* 128 KiB per source, 64 nested modules. Ordinary `.form` builds, `--check`
  and `--audit` allow 768 KiB total per closure, 524288 term actions and
  192 million units of reduction fuel. The sealed release proof retains
  128 KiB total, 131072 actions and 48 million units.
  No individual program or output limit is enlarged.
* 1 MiB expanded job stream, 16384 explicit declarations, bounded term depth,
  heap and reduction fuel. Failure to fit is a rejection, not an unproved
  assumption. A separate direct RV64 parser invocation uses the original
  128 KiB frames unless a larger checking frame is explicitly supplied.
* `--audit` sorts and checks each top-level `FormLang/*.form` independently,
  including new files and the imported definitions of each root. Required
  integration roots are in `host.txt` from row 200. Missing required roots,
  non-identifier stems, symlinked roots or directory, unreadable entries,
  more than 4096 roots and incomplete checks fail. It is not a recursive
  filesystem search, a freeze of the whole checkout, a statement-equivalence
  proof or a replacement for the transitive Lean axiom audits. Use a stable
  checkout. `--check` prints the declarations for an individual closure.

The [three reflection atoms](FORM-COMPILER.md#image-reflection) share the
same compilation. After the term source's NUL, `proofs.form` appends three
counted spans: the ISA's 64-bit words, normalized program bytes from before
named assembly, and 32-bit words from ELF offset `0x5000` through EOF.
`parse.form` snapshots the referenced data before its output can overwrite
it. It expands the atoms into ordinary terms, splitting payload words in
little-endian order. The kernel accepts neither a quotation opcode nor a
precomputed equality. Correct staging, elaboration and output writing are
still trusted. A consistent but incorrect quotation could fool this check.
`scripts/test-reflected-copy.py` compares the two hosts, file contents and
observed guest state, and checks rejection before output replacement.

`term.form` memoizes completed capture-avoiding rewrites in 16,384 slots
local to the checking frame. A hit requires the same canonical node,
substitution, cutoff and lift, not just the same slot. A nested rewrite
may reuse a slot, so the caller saves its key on its continuation and only
publishes a result on return. The table starts empty even on dirty RAM.
This reuses computations, not type judgments or earlier module verdicts.

The heap holds 2,333,334 six-word nodes. Only **between** declarations,
with empty working stacks, can the kernel compact it. Both the value and
type of every checked global are roots. A backward scan marks their older
children. A forward scan moves retained terms in order, using forwarding
links to relocate child and global pointers. The kernel rebuilds the lookup
indices and empties the rewrite cache. The first threshold is 1,200,000
nodes, then 600,000 new nodes after each compaction. Every sweep charges
six fuel units per allocated node. A single declaration can still exhaust
the heap. [TermHeap](FORM-TERM-HEAP.md) proves the graph properties, not
the implementation. `scripts/test-term-native.py` tests repeated moves and
rejection when a moved term is given a different type.

## Reproduction versus provenance

`--rebuild` compiles each listed module into Form instructions and passes
those and the next resource table to the embedded Linux backend. It does not
install anything unless the specified output is the installation path. For
changes to backend, assembler or module list, rebuild into a separate path,
run that image to rebuild again, then require two identical generations.
The first transition can still contain the previous table's module set or
code emitted by the previous backend. Verify a changed seed independently
before trusting it. A digest in the same checkout is not authentication.

`--bootstrap` needs procfs (`/proc/self/exe`), fork/exec/wait, and an
executable local filesystem for a new directory with a trusted existing
parent. It rejects a changed host, stale pin, bad input or failed target
gate. `targets.form` checks the SHA-256 manifests and inputs, then uses
`rv64.form` to execute the pinned RV64 compiler payload and subsequent
outputs, the pipeline and both generated register-assembler payloads.
`replay.form` executes the generated Form ISA images. The child `form2`
executes with an empty environment and reproduces `form3` using the same
sources. The following complete byte strings are compared, not just program
segments or digests:

| Inputs or output files | Required equality |
|---|---|
| `form2`, `form3` | running Linux executable |
| `native2.elf`, `native3.elf` | `bootstrap/native.elf` |
| `pipeline.elf` | `bootstrap/seed.elf` |
| `compiler2.bin`, `compiler3.bin` | each other, with pinned first digest |
| `stage1.ser` | compiler-produced input used to replay `stage2.bin` |
| `stage2.bin`, `stage3.bin` | each other, with pinned first digest |

The independent reference gate also compares all eight target outputs,
including `stage1.ser`. `scripts/check-linux-seed.py` rebuilds the Linux ELF
without running that ELF: the RV64 compiler, assembler, module readers and
Linux backend execute in QEMU. It checks all bytes and the digest file.
`scripts/bootstrap.sh --check-reference` additionally regenerates Lean
artifacts, runs the original QEMU gates and proof audits, and checks the
registered policy's Lean witness. These independent checks require their own
trusted tools. `python3 scripts/check-lean-free.py` is an **external test**:
it copies a minimal kit without scripts, Lean sources or caches, and runs
the actual Form commands with empty `PATH`. It is not a build dependency.

## What a pass means

* **Checked mathematics:** See [compiler](FORM-COMPILER.md),
  [math](FORM-MATH.md) and [release](FORM-RELEASE.md) for native proof
  statements and hypotheses. The Lean [RV64 theorem](M1-FIXED-POINT.md)
  concerns the modeled cold machine, not this Linux code generator.
* **Observed:** equality of artifacts in a particular run. The bounded RV64
  interpreter starts at the modeled **post-boot** state. It is not an
  emulation of boot CSRs, hardware or firmware. Identical rebuilds alone
  cannot rule out a common bug, a compromised seed or a wrong model.
* **Trusted:** the checkout and seed, Form kernel and lowering, Linux backend,
  OS and hardware. `files.form` requires complete regular-file snapshots,
  checks sizes and descriptor identity, stages to an exclusive sibling,
  verifies readback, and commits with a single same-directory rename. See
  [file boundary](M1-IO.md). Assume stable private paths and entries and
  unambiguous local rename. This is not a power-loss guarantee or an atomic
  transaction over an entire bootstrap directory. A failed multi-file build
  may leave a partial directory. Discard it and retry with a fresh name.

`--check-release ... --profile ... [--evidence ZIP]` checks the sealed
Form proof without Lean. The optional deterministic evidence ZIP is **not**
a certified publication. To publish the registered toy example, use
`--publish` with `--certificate ReleaseWitness.demoLiteral`. This requires no
Git checkout or external tools. Asking for the named Lean witness also
requires Git and Lake and cannot fall back to Form. See the
[publication contract](RUNTIME-RELEASE.md).
