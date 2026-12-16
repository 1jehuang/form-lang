# Cold monitor for Linux x86-64

`bootstrap/zero/monitor.hex` encodes a 1,240-byte Linux executable, not a
compiler or a copy of `form`. It needs no dynamic loader, libc, existing
Form executable or subprocesses. Run it **only with reviewed inputs** from
the root of a trusted source tree. The executable takes no arguments.

## Extract or rebuild

Start with a fresh private executable directory `$d` outside the checkout.
These Bash builtins decode the hex without storing binary bytes in a shell
variable. `chmod` sets the executable bit once.

```bash
while read -r row; do
  while [[ $row ]]; do
    printf '%b' "\\x${row:0:2}"
    row=${row:2}
  done
done < bootstrap/zero/monitor.hex > "$d/monitor"
chmod 700 "$d/monitor"
```

For an independent comparison with the assembly listing, use GNU binutils:

```bash
as --64 bootstrap/zero/monitor.S -o "$d/m.o"
readelf -r "$d/m.o"  # expect no relocations
objcopy -O binary -j .text "$d/m.o" "$d/rebuilt"
cmp "$d/rebuilt" "$d/monitor"
od -An -v -tx1 "$d/rebuilt" | tr -d ' ' | cmp - bootstrap/zero/monitor.hex
```

The decoded SHA-256 observed here was
`f35510fec95a89653f0c6a8f1be880545b66052ba4875a118a38f820fb8a147e`.
The listing supplies its own ELF header, with code at `0x400000` and a
separate zero-filled writable region for scratch, decoded code and RAM.
No linker is needed. Inspection can start at file offset 176 with two
NUL-terminated paths, immediately followed by the entry code.

With the complete source closure present, run `"$d/monitor" > "$d/candidate"`.
Discard the output on failure. Compare a successful result with the intended
release independently before using it. The monitor does not validate ELF
output or decide what sources constitute the release.

## Contract

1. Parse `bootstrap/registers-seed.form` as `A N` and exactly `4*N` unsigned
   decimal fields. Use canonical single separators and no trailing newline.
   Read `bootstrap/zero/birth.form` into guest cell 524288 onward, one ASCII
   byte per word plus NUL. Each initial file is limited to 131072 bytes.
2. Run that assembler in the guest. Require `[524285] = 0` (no vector
   prefix). Parse `[524287]` cells starting at 1048576 as another A block,
   into separate code storage. Clear the guest. The host now starts all zero.
3. Run the resulting birth program. Each invocation starts at instruction
   zero with 27 fresh 64-bit registers. The host has 33554432 words. Its
   upper 16777216 words are the guest, addressed from zero by guest code.
   Code passed via command 3 is read in place, not snapshotted.

For a row `(op,a,b,c)`, 0 loads literal `b` into register `a`. Ops 1 and 2
set `a` to checked unsigned addition or saturating subtraction of registers
`b,c`. Op 3 loads from the address in `b` into `a`. Op 4 stores register `b`
at the address in `a`. Op 6 branches if `a` holds zero, with sign `b` and
magnitude `c`. Op 7 jumps with sign `a` and magnitude `b`. Displacements
are in instructions from the current PC, 0 forward and 1 backward. Reaching
the exact end returns from a guest but fails for birth. Unsupported opcodes
and out-of-range memory accesses fail. There is no ISA syscall operation.

Only a host store to cell 9999 dispatches a command. Let X, Y, Z denote
host cells 9995, 9996, 9997 respectively:

| Value | Effect |
| --- | --- |
| 1 | Zero the entire guest. |
| 2 | Open the NUL-terminated ASCII path at X (up to 4095 bytes) read-only. Read at most Z nonzero ASCII bytes into Y onward, widened, append a zero cell and publish length excluding NUL in 9998. Excess input fails. Reserve Z+1 cells. Z must be at most 16773119. |
| 3 | Run Y raw words at host index X as guest instructions. Y must be divisible by four. Memory persists unless explicitly cleared. |
| 4 | Write Y little-endian 64-bit words at host index X to stdout and exit successfully. |

Other commands fail. Guest stores to guest cell 9999 are ordinary writes.

## Evidence and limits

In an isolated tree with the real register seed, this replacement birth
printed one word (hex `41 00 00 00 00 00 00 00`):

```text
registers a
[10000] = 65
[9995] = 10000
[9996] = 1
[9999] = 4
```

A second scratch birth read `AB` with limit 2 over a nonzero terminator,
ran the same guest twice and cleared it. The guest stored 4 at 9999 and
stored a fresh register at 10000 before changing that register to 99.
Observed output words were `65 66 0 2 4 0 0` (bytes, terminator, length,
guest command cell, fresh register, cleared cell). Limit 1, command 5,
host fallthrough, 23 guest code words, host index 33554432 and malformed
birth each returned status 1 with empty stdout in separate tests.

These are observations, not a proof of equivalence to `replay.form` or of
compiler correctness. This interpreter does not enforce replay's memory
policy, fuel, canonical unused operands or validation of untaken targets.
It assumes well-formed, in-range decimal literals, stable code, terminating
programs, trusted paths and regular files. In particular, decimal conversion
can wrap, and paths are not confined. Review the seed, birth, transitive
inputs and decoded machine code. Trust also remains in extraction, the CPU,
Linux ELF loading, filesystem and syscall behavior. A matching rebuild tests
byte agreement, not the honesty of those components.
