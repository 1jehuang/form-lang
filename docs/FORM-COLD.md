# Cold start from Form text

From the root of a **trusted, stable checkout** on x86-64 Linux, decode the
small monitor and give its stdout a new file. No existing Form executable,
ELF template, module images, Lean installation or compiler is an input to
this build. The monitor itself is machine code, not a Form proof.

```sh
set -eu
d=$(mktemp -d)
xxd -r -p bootstrap/zero/monitor.hex > "$d/monitor"
chmod 700 "$d/monitor"
"$d/monitor" > "$d/cold"
```

Only use the output after successful exit. To independently inspect the
monitor encoding, assemble `bootstrap/zero/monitor.S` with GNU `as --64`,
extract `.text` with `objcopy -O binary -j .text` and compare to the decoded
monitor. Neither tool is needed for the hex route.

For a differential check, keep the checkout unchanged and run:

```sh
./form --rebuild "$d/reference"
cmp "$d/reference" "$d/cold"
chmod 700 "$d/cold"
"$d/cold" --rebuild "$d/again"
cmp "$d/cold" "$d/again"
```

The first comparison uses the existing compiler only as an oracle. A pinned
`./form` can itself differ when sources have moved since its last build.
The second checks one self-rebuild. Neither is a general correctness proof.

After this first build, `--bootstrap` derives the raw assembler text and
both RV64 images itself. It needs none of `bootstrap/registers-seed.form`,
`bootstrap/native.elf` and `bootstrap/seed.elf`. If present, all three are
checked as exact historical witnesses. This does **not** eliminate the
textual register assembler as an input to the initial cold start.

## What runs

1. The monitor parses the raw `A` block in `bootstrap/registers-seed.form`,
   runs it on `bootstrap/zero/birth.form`, parses the resulting block and
   starts birth with fresh memory. Birth reads the seed again and decodes
   it in Form. Slot 8 must reproduce the **exact seed text** from
   `bootstrap/registers.form`, including its length and separators.
2. Birth reads `bootstrap/host.txt` unchanged. Three-digit keys 407 through
   463 name modules 7 through 63. Missing slots are skipped. The current
   prefix Sys inputs are `native.form` (7), `logic.form` (13) and
   `affine.form` (15). All other entries are scalar named programs assembled
   with the seed. The scanner accepts decimal operands, whitespace and
   statement-leading `#` lines in the layout used here. `S` concatenates,
   `L R T P M F` emit records and `A` copies records. Fence opcode 5 is
   data in the checker images, never a monitor instruction.
3. Before linking, run the lowered `native.form` on its own text. Check
   the exact returned ISA length and all 13,560 words against the cold
   lowering. Clear guest RAM, reload the text, and **run that generated
   ISA**. Require the same ISA and compare all 10,675 ELF words to the
   first generation, checking every word fits 32 bits. The first ISA is
   saved at host word 7100000 and the ELF at 7000000 with length at 110.
   The [bare RV64 monitor](FORM-BARE.md) exposes both compiler outputs to
   an external observer. The Linux monitor writes only the linked host.
4. For `I r yes no`, a zero branch skips `no` and a forward jump. The jump
   skips `yes`. Birth rotates the already lowered arms without changing
   their internal relative offsets. `W` exits over the body and back edge.
   Distances count instructions from the current instruction, not cells.
5. As in `rebuild.form`, the frame is `(id, word count, ISA words)*`, zero,
   resource byte count and one cell per resource byte. Birth clears guest
   RAM, stages this frame at guest 524288, runs the actual slot 17
   `linux.form` image and publishes 320 to 800000 packed words from guest
   2097152 using the result count at 524287.

## Boundary and assumptions

Host addresses are 64-bit cell indices. The upper half of 33554432 cells
aliases guest RAM at offset 16777216. Birth uses low host cells for paths
and slots, 100000 for seed text, 200000 for resources, 300000 for seed ISA,
1000000 for prefix frames, 2000000 for arm rotation and 6000000 for the
link frame. Stores to host 9999 request exactly these operations:

| Value | Action |
| --- | --- |
| 1 | Clear guest RAM |
| 2 | Read NUL-terminated path at pointer in 9995 into cells at pointer in 9996, maximum 9997 bytes, append NUL, return length in 9998 |
| 3 | Run guest with fresh registers on four-word records at host pointer 9995 for 9996 words |
| 4 | Write 9996 packed little-endian words from host pointer 9995 and exit successfully |

Trust the decoder, monitor, machine, OS, filesystem and all text inputs.
Assume regular ASCII files, stable paths, canonical well-formed tools fitting
these regions and arithmetic within monitor limits. This route does not
validate arbitrary inputs, sandbox paths, run proof admission or authorize
release. A mutually compromised assembler and seed could agree. Reaching
the end of birth without output is a failure, not a successful empty build.

Earlier controls (before the kit modules) in a scratch directory with the two initial
Form files, resource and 33 listed modules: both complete comparisons passed.
Separately appending `[1] = 2` to the assembler, appending a newline to the
seed, replacing the first native `S` with `Q`, or emptying `linux.form`
each gave nonzero exit and zero output bytes. These are regression examples,
not claims of rejection for every malformed input.

The 40-text input at `c4ea851` reproduced the same 1,521,840-byte
Linux host via the Linux monitor, the bare RV64 monitor and the independent
RV64 compiler build. See [the transport and hashes](FORM-BARE.md). Corrupting
the saved ISA or ELF, changing the ELF end pointer or making a dword too
wide in scratch copies caused the cold builder to fail without output.
