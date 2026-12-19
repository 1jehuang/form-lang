# Build the Linux compiler without `form`

From a trusted checkout or kit on Linux x86-64, decode the
[monitor](FORM-MONITOR.md) on an executable filesystem. It runs the
compiler sources without an existing compiler, ELF template or Lean.
Discard the output on any failure.

```sh
set -eu
d=$(mktemp -d)
xxd -r -p bootstrap/zero/monitor.hex > "$d/monitor"
chmod 700 "$d/monitor"
"$d/monitor" > "$d/cold"
```

Compare with independently trusted bytes before running the result. For a
matching checkout, these optional checks compare a rebuild by the existing
host, then a rebuild by the cold compiler itself:

```sh
./form --rebuild "$d/reference"
cmp "$d/reference" "$d/cold"
chmod 700 "$d/cold"
"$d/cold" --rebuild "$d/again"
cmp "$d/cold" "$d/again"
```

## From text to the host ELF

1. The monitor interprets the raw `bootstrap/registers-seed.form` assembler
   on `bootstrap/zero/birth.form`, clears guest RAM and runs the result.
   Birth uses the assembler on `bootstrap/registers.form` and requires the
   **exact** original seed text including separators. Installed `--bootstrap`
   can derive this text, but a cold start needs it as input.
2. Keys 407–463 in `bootstrap/host.txt` name slots 7–63. The cold export,
   both monitors and the hosted rebuild allow 32,999 resource bytes. Birth lowers
   `native.form`, `logic.form` and `affine.form` (7, 13, 15) as prefix Sys.
   Other occupied slots use the assembler first. Jumps count instructions
   from the current PC. Fence opcode 5 is data, not a monitor instruction.
3. Birth runs the lowered native compiler on its own text, then its newly
   generated ISA on that text in cleared RAM. Both ISA outputs must equal
   the lowering. Both RV64 ELFs must agree in all 10,675 32-bit words.
   Cell 110 holds that count. The ELF and ISA start at host cells 7,000,000
   and 7,100,000. The [RV64 monitor](FORM-BARE.md) exposes both builds.
4. Birth stages `(slot, word count, ISA words)*`, zero, resource byte count
   and the resource bytes (one per cell) at guest 524288. Slot 17
   (`linux.form`) emits packed words at 2097152. Cell 524287 must report
   320–800000 words. On Linux only this host ELF goes to stdout.

Host cell bases: seed text 100000, resources 200000, seed ISA 300000,
prefix frames 1000000, arm rotation 2000000, link frame 6000000.
See the [port and memory contract](FORM-MONITOR.md#interpreter-contract).
Use stable, regular ASCII inputs fitting these regions. A compromised seed
and assembler could agree. This build neither checks arbitrary source proofs
nor authorizes release.
