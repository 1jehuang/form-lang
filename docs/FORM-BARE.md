# Cold build and application checks on bare RV64

The RV64I monitor interprets the [cold builder](FORM-COLD.md) in RAM.
It produces the Linux x86-64 host and RV64 compiler as **data**, without a
guest OS, filesystem, firmware services or existing compiler. It never
executes either ELF. An optional application runs through the newly built
Form ISA compiler, not the emitted application code.

## Prepare inputs from the kit

Use new names in a trusted, stable directory:

```sh
./form --cold-input tools.bin
./form --bare-request examples/mixed.form job.bin
./form --bare-request --kind check FormLang/Refine.form check.bin
```

Export resolves imports but **does not check proofs**. It packs the entry as
`Root.form` with reached siblings (at most 4096 files including the entry).
An imported `Root` would collide. Supply one request per boot.

The bare compiler has no contract registry. Both `--bare-request` and the
bare compiler reject headers such as `implements "form-isa/add-u64/v1"`,
even if the program also has a local proof.

There is no `--unverified` export option or request field. Every application
goes through slot 23. Executable requests need a checked `by affine` claim
about the last destination or a whole-ISA theorem linking an earlier model
to `@image` (see the [kit tutorial](../README.md)). A theorem about an
untouched register or a derived property of the image alone is insufficient.
Declaration-only libraries can use `check` without program code. Before an
ELF is returned, the same scalar translation check as on Linux compares the
pending wrapper, literal sequences, control transfers and remaining payload
with the pinned envelope and the ISA rows supplied to the proof checker.

## Reproduce from the full repository

These external tests require Python 3.9+ and `qemu-system-riscv64` on
`PATH` or `--qemu /absolute/path/to/qemu-system-riscv64`. The first command
packs the source texts independently, without executing `form`. The second
uses the prepared files above. All output files must be new.

```sh
python3 scripts/test-cold-virt.py --source-only --output cold --native-output native.elf
python3 scripts/test-cold-virt.py tools.bin --request job.bin --output mixed.elf
python3 scripts/test-cold-virt.py --application FormLang/Equality.form --kind check
```

With `--application`, supply dependencies via repeated `--include path/Name.form`.
`--kind` accepts `elf` (default), `form`, `serialized` or `check` (no file).
`--reference FILE` compares bytes. A host build without output options
compares against `./form`. The observer always checks the RV64 compiler pin
on success and compares a present `bootstrap/native.elf` on host builds.

`python3 scripts/test-cold-virt.py --controls` compares the host export to
independent packing, boots changed tools and checks valid and rejected
applications against Linux. A full 2 MiB tools archive must reproduce both
compilers. One extra byte fails packing, and a missing final body terminator
must fail in the monitor rather than read into the application request.
The complete `FormLang/KernelReset.form` passes. Removing its raw-image
theorem fails even with the derived proof intact. Other refusals include a
changed layout offset, a duplicate tool key and a contract header packed
directly into the request. `python3 scripts/test-cold-sources.py` rebuilds
the seed and both monitor encodings using Python, GNU binutils, Clang and LLD.

## Transport contract

QEMU `virt`, TCG, one little-endian hart, `-bios none`, 512 MiB zeroed RAM.
The reset ROM enters machine mode at `0x80000000`. Load raw bytes before reset:

| Address | Input |
| --- | --- |
| `0x80000000` | Decoded `bootstrap/zero/virt.hex` (2400 bytes). |
| `0x81000000` | Up to 2 MiB: `bootstrap/host.txt`, `bootstrap/registers-seed.form`, `bootstrap/zero/birth.form` and the paths at keys 407–463. |
| `0x81200000` | Optional: little-endian u64 kind (0 none, 1 ELF, 2 ISA, 3 Sys, 4 check), u64 body length, then up to 2 MiB of application texts. |

Both text blobs repeat `name NUL body NUL` in strictly increasing ASCII
name order with one extra final NUL. Both limits include this framing.
The monitor reads tools only in `[0x81000000, 0x81200000)`, even with no request.
The request has its own 16-byte header followed by its bounded body.

File bodies are nonempty ASCII without NUL. Tools use repository-relative
paths. Applications use flat identifiers
of up to 250 bytes plus `.form`, each source ≤131072 bytes. The compiler
still allows at most 1 MiB of application source including imports.
The observer validates framing. The monitor uses bounded first-match lookup
for tools and checks the complete request framing before application lookup.

Path scratch starts at `0x80011000`, stack below the tools blob, seed text
at `0x82000000`, records at `0x83000000`. Host and guest cells start at
`0x8f000000` and `0x97000000`, ending before `0x9f000000`. The
[interpreter ports](FORM-MONITOR.md#interpreter-contract) use memory instead
of files and stdout. ADD wraps and a single-hart fence has no effect.

For applications, the monitor indexes both addresses and lengths for the
three-digit keys in `host.txt`
before calling slot 23 on `Root.form`. The compiler can reset the guest
arena, read regular files from the request, and invoke slots 7–16, 21, 37,
47–48 and 57–62. These include the declaration expanders and the ordinary
module header check. This is **not** the Linux driver: there is no system
assembler, architecture admission, object writer or publisher in this path.

## Read the result

At `0x80010000`, little-endian u64 cells give status (0 pending, 1 published,
2 failed), address and byte length. The monitor writes status last and parks.
Applications add width, declaration count, verdict and diagnostic. Success
requires a positive declaration count, verdict 1 and diagnostic 0. Diagnostic
977 denotes a disallowed contract header, 994 denotes missing proof linkage
and 996 denotes a failed RV64 translation check. Each 8-byte cell holds one
4- or 8-byte word. Check-only requires zero address, length and width with a
positive count.
Failure supplies no output. A timeout is not a rejection.

The observer stops the VM, confirms it stopped, rereads the descriptor and
checks bounds and word widths. It also reads 10675 words from host cell
7000000 (count in cell 110), packs each as little-endian u32 and checks the
native digest. These are observations, not proofs of emulator, compiler or
hardware correctness. Trust the sources, monitor, observer and reset/memory
model. Assume fitting operands, layouts and terminating tools.
