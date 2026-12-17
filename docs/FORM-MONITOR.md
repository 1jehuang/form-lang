# Linux x86-64 cold monitor

`bootstrap/zero/monitor.hex` encodes a 1,240-byte static executable with
its own ELF header. It reads trusted source files from the current directory,
takes no arguments and needs neither libc nor a linker. See
[cold start](FORM-COLD.md) for use and the builder's cell map.

## Inspect the bytes

With Bash, GNU binutils and a fresh private directory:

```bash
set -eu
d=$(mktemp -d)
while read -r row; do
  while [[ $row ]]; do
    printf '%b' "\\x${row:0:2}"
    row=${row:2}
  done
done < bootstrap/zero/monitor.hex > "$d/monitor"
as --64 bootstrap/zero/monitor.S -o "$d/m.o"
readelf -r "$d/m.o"  # expect no relocations
objcopy -O binary -j .text "$d/m.o" "$d/rebuilt"
cmp "$d/rebuilt" "$d/monitor"
```

## Interpreter contract

The seed is `A N` followed by `4*N` unsigned decimal words, one space or
LF before each number, no trailing separator. Seed and birth are each at
most 131072 bytes. The assembler reads birth from guest 524288 (one byte per
word then NUL). Cell 524285 must be zero. Cell 524287 gives the length of
the new `A` block at 1048576. The monitor parses it separately and clears
the guest. The upper half of 33554432 host words aliases the 16777216 guest
words. Each run gets 27 zeroed 64-bit registers and starts at PC zero.

Rows `(op,a,b,c)` use op 0 for literal `b` into `a`, 1/2 for checked add
or saturating subtract of registers `b,c` into `a`, 3 for load via `b`
into `a`, 4 for store `b` via `a`. Zero branch 6 tests `a` with sign and
magnitude `b,c`. Jump 7 uses `a,b`. Offsets count instructions from the
current PC (0 forward, 1 backward). The exact end returns from a guest but
fails for birth. Unsupported ops and out-of-range memory accesses fail.

Only a **host** store to 9999 requests a command. X, Y, Z are the values
in host cells 9995–9997. Other commands fail.

| Command | Effect |
| --- | --- |
| 1 | Clear guest memory. |
| 2 | Read the NUL-terminated ASCII path at X (≤4095 bytes). Widen up to Z nonzero ASCII bytes into Y, append zero and return length in 9998. Reserve Z+1 cells. Z ≤ 16773119. Reject excess input. |
| 3 | Run Y raw words at X in place as guest code. Y must be divisible by four. Memory persists. |
| 4 | Write Y little-endian 64-bit words from X to stdout and exit successfully. |

Review the decoded machine code and every input. Assume stable paths and
code, in-range decimals, termination, correct Linux loading, syscalls,
filesystem and CPU. Paths are not confined. Decimal conversion can wrap.
This monitor does not enforce replay fuel, unused operands or untaken targets.
Byte agreement is not a correctness proof.
