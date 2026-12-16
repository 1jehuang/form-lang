# Building Form in bare RV64 RAM

The default artifacts are the **Linux x86-64** `form` executable and the **RV64**
`native.elf` compiler. A small RV64I monitor runs the
same [cold builder](FORM-COLD.md), including the textual assembler seed,
assembler self-check and `bootstrap/linux.form` emitter. The emitted bytes
are data. No x86 instructions, guest OS, filesystem, firmware services,
semihosting or host compiler participate in the running build. This is a
reconstruction and application runner, not a second compiler or release gate.

## Reproduce

Run from a stable, trusted source tree with Python 3.9+ and
`qemu-system-riscv64` on PATH (or pass `--qemu /absolute/path/to/qemu-system-riscv64`).
This route needs neither a previous `form` nor an assembler:

```sh
set -eu
d=$(mktemp -d)
python3 scripts/test-cold-virt.py --source-only --output "$d/cold" --native-output "$d/native.elf"
```

The observer reads the text files, packs them without changing their
contents, decodes `bootstrap/zero/virt.hex`, boots, stops the VM and copies
the reported bytes into **new** files. It never runs either output. Omit
both output options to compare every host byte against `./form`, or specify
`--reference FILE` for an explicit oracle with either mode. The native hash
is always checked. If `bootstrap/native.elf` exists in the observer tree,
the observer also compares every byte against it. A pinned binary is only an
oracle for its own snapshot. In particular `--rebuild` selects modules
from the *running* image, which may not yet include new resource slots.

For an integrated regression with a matching executable:

```sh
python3 scripts/test-cold-virt.py --controls
```

This first invokes `./form --cold-input inputs` in a fresh directory with
just the source texts. It requires the Form export to equal the independent
packing byte for byte, boots the export and requires the entire stopped
output to equal `./form`. A positional path instead uses an existing export
and never executes `form`. None of these routes passes an executable or
precompiled module to the VM as a build input.

To verify the checked-in 2,084-byte monitor encoding independently, with
Clang, LLD and `xxd`:

```sh
clang --target=riscv64 -march=rv64i -mabi=lp64 -nostdlib -fuse-ld=lld \
  -Wl,-Ttext=0x80000000,--oformat=binary bootstrap/zero/virt.S -o "$d/virt"
xxd -r -p bootstrap/zero/virt.hex > "$d/decoded"
cmp "$d/virt" "$d/decoded"
```

## Compile or check a program with no guest OS

```sh
python3 scripts/test-cold-virt.py --application examples/mixed.form --output "$d/mixed.elf"
python3 scripts/test-cold-virt.py --application bootstrap/native.form --output "$d/compiler.elf"
python3 scripts/test-cold-virt.py --application FormLang/Equality.form --kind check
```

With the installed Form host, **both** memory inputs can instead be
prepared with no shell tools, scripts, emulators or package managers:

```sh
./form --cold-input "$d/tools"
./form --bare-request examples/mixed.form "$d/job"
./form --bare-request --kind check FormLang/Refine.form "$d/check"
```

The first input goes at `0x81000000`. Put **one** request at `0x81200000`.
To exercise a prepared pair with the external observer, run
`python3 scripts/test-cold-virt.py "$d/tools" --request "$d/job" --output "$d/out"`.
The observer compares the compiler input against the current sources and
validates the request framing. It does not run an installed host. Request
export reuses the ordinary resolver, not the checker: a successful export
of a false theorem is **not** acceptance by the target. The canonical
transport includes only reached siblings and maps the entry to `Root.form`.
An imported sibling called `Root` would collide, so export refuses it.
Limit: 4096 files including the entry. Use fresh output names. In both
commands the application and tools are trusted regular files from stable
directories. The file names do not confer trust in their contents.

Application mode uses just the compiler texts by default. Pass each required
sibling as `--include path/Name.form`. The root is mounted as `Root.form`.
The only optional byte oracle is `--reference FILE`. Check-only has no byte
output. The ROM uses the same `compile.form` as Linux, with in-memory reads
and no access to any ambient files. The compiler runs in its newly generated
**Form ISA** representation, not by executing its RV64 ELF. No application
output is executed. The Python script and QEMU are an external test fixture.

## Transport contract

* QEMU `virt`, one little-endian hart, TCG, 512 MiB initially zero RAM,
  `-bios none`. Reset ROM transfers control in machine mode to `0x80000000`.
  The two raw loader devices install the decoded monitor there and one
  contiguous text blob at `0x81000000`. No ELF loading, entry-point override
  or disk. The monitor ignores the device tree and reserves the top 16 MiB.
* At most 1 MiB: repeat `name NUL body NUL` in strictly increasing ASCII
  filename order, then one extra NUL. Names are repository-relative. Bodies
  are unmodified nonempty ASCII without NUL. Include `bootstrap/host.txt`,
  `bootstrap/registers-seed.form`, `bootstrap/zero/birth.form` and the
  nonempty module paths at resource keys 407 through 463. The harness checks
  canonical bytes. The monitor only needs bounded, exact first-match lookup,
  not sorting or validation of the entire archive.
* Scratch: path at `0x80011000`, stack grows down from the blob base, seed
  text at `0x82000000`, parsed records at `0x83000000`. The seed runs on
  birth in guest RAM. The monitor parses that result, clears guest RAM and
  runs birth in host RAM. It never jumps into the generated bytes.
* As in `monitor.S`, each invocation has 27 fresh zero registers and a
  four-word relative instruction stream: literal, checked add, saturating
  subtract, load, store, zero branch and jump (0–4, 6, 7). PC equal to
  instruction count returns. Host cells start at `0x8f000000`, guest cells
  at `0x97000000`, both end before `0x9f000000`. Each cell is eight bytes.
  Host stores to 9999 select the [same four ports](FORM-COLD.md), using
  9995–9998 for arguments and results. Clear and run act on the guest.
  Read widens text into cells and appends zero. Publish gives a pointer
  into RAM instead of writing stdout. Guest stores do not trigger ports.
* An optional third loader at `0x81200000` holds two little-endian u64
  values (kind and body size), then at most 2 MiB of framed application
  texts as above. Kind 1 is ELF, 2 Form ISA, 3 serialized Sys, 4 check.
  A zero kind keeps the ordinary cold build. Names are flat identifiers
  up to 250 bytes with `.form` appended. Each source is 1 to 131,072
  bytes. Ordinary import and aggregate checker bounds still apply.
* On a request the monitor intercepts birth's publish and calls module 23
  for `Root.form`. It implements read-only file service 20 and runs modules
  7–16 in guest RAM (7 from the new ISA image), 21, 23 and 37 in host RAM.
  Application ADD wraps and the single-hart fence is a no-op.
* For host reconstruction at `0x80010000` three little-endian 64-bit words report status, physical
  output address and byte length. Status 0 means unfinished. Publish writes
  address and length before status 1. Failure sets status 2 without output.
  Both park in a `wfi` loop. The observer polls status with QMP `pmemsave`,
  issues `stop`, confirms the VM is not running, rereads the descriptor,
  checks bounds and saves the whole Linux span. No interactive input or memory
  writes after reset. A timeout is **not** an accepted failure control.
* Application results occupy seven u64 cells there: status, address, byte
  length, width, declaration count, verdict, diagnostic. Successful emit
  has status and verdict 1, diagnostic 0 and one 4- or 8-byte word per
  eight-byte cell. The observer checks the expected address, bounds and
  narrowing. Check-only requires zero address/length/width and a positive
  count. Status 2 carries no output and may report a compiler diagnostic.
* Before linking, birth runs the Form native compiler on itself, checks
  the reproduced ISA and runs that ISA again. It requires both native ELF
  results to match. No new port is needed: after successful stop the
  observer reads host cell 110 (exactly 10,675) and cells 7,000,000 through
  7,010,674 inclusive from the same RAM. It rejects values wider than 32
  bits, packs each word little-endian and checks the SHA-256 below. This
  observes the generated ELF, not execution of that ELF.

## Evidence and limits

On QEMU 11.1.2 the 315,598-byte Form export at `c4ea851` matched independent
packing. Both outputs matched the checkout byte for byte:

| Output | Bytes | SHA-256 |
| --- | ---: | --- |
| `form` | 1,521,840 | `394505da49ef2062fc79faa3a84e4aaabf779c80ba1c8b16d74162508d9e4a99` |
| `bootstrap/native.elf` | 42,700 | `a8c632f7b0836f6eca21422a04bba9933cd98acd2027ab6b1fd52dd4dc8af1b4` |

Repeating the source-only command in a tree with just the 40 texts, without
either executable, gave identical files by external `cmp`.
`--controls` boots each mutation separately and requires `(2, 0, 0)`:
missing birth, trailing LF on the seed, non-ASCII resource prefix, appending
`[1] = 2` to `registers.form`, and empty `linux.form`.
The default controls compare prepared requests to independent framing,
then compare the stopped output and declaration
count to Linux for mixed proofs, reflection, Sys serialization, SIMD,
wrapping addition, the assembler, compiler self-application and a sibling
import. False affine, logic and term claims, stale reflection, missing
imports and a check with no proofs must report failure with no payload.

This is observed equality for concrete snapshots, not a proof of the
interpreter, emulator, emitter or hardware. Trust reset and memory behavior,
the monitor bytes, QEMU, the external observer and the source snapshot.
Assume well-formed tools and canonical decimal operands fitting unsigned
64 bits, the cold builder's layouts and bounds, and termination. No claim
of rejecting all malformed inputs, independence from shared source bugs,
kernel soundness, physical cycle bounds or executing the emitted ELF follows.
