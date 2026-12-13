# Paired reporting slice

Run at the form-lang root with the existing ELF. No VM, port I/O or image rebuild:

```sh
lake build FormLang.Backend.X64Receipt
scripts/check-proof.py FormLang/Backend/X64Receipt.lean
lake env lean --run scripts/kreceipt/Test.lean .lake/serverless/paired.elf
```

`Receipt.accept` pins the ELF32 program headers and 519 bytes in total, not
an entire trusted boot image. The regression checks the file at runtime,
then corrupts each pinned byte in memory. This is not a Lean proof about
filesystem I/O. The two supervisor loads have VA = offset + `0xff000`.

| File range (hex, end exclusive) | Checked contents |
| --- | --- |
| `1282..1295`, `132e..1337` | timer bypass, call trace, zero-next branch to done |
| `1383..140d` | `scripts/serverless/payload.inc` trace through yielded RET |
| `1d94..1db4` | NUL-terminated done and failure banners |
| `2010..2031`, `2031..2044`, `2044..206b` | `scripts/formboot/console.inc` hex, putc, done through HLT |
| `a018..a028`, `14018..14028` | initial data pointers and trusted slot IDs |

Require `accept` before interpreting `program` or `linkedPair`. `decoded`
recovers guards, branch targets, report operands, hex count and banners.
Other instructions including relative calls, console bodies and timer bypass
are checked by exact encoding and given restricted block semantics, not
proved from a general x86 decoder. `checked_interrupt` covers any saved
vector reaching this slice: timer and yield are silent, other non-exits
emit slot/0/0, malformed exits transfer to FAIL rather than returning a row.
A fault and a canonical invalid response are indistinguishable on the wire.

`checked_pair` assumes ordered exits A then B with canonical response words
and transfer to done. Each of three fields has 16 lowercase hex digits and
a space, including before LF. The strict reader round trips both responses
and requires the exact DONE banner. `checked_wire` proves 119 queued COM1
writes given eventual LSR bit 5 per byte. The terminal codes are OUT values
16/17 to port `0xf4`, not host process statuses.

Assume correct long-mode execution and relocation, executable console bytes
(in the RW load), stable code, stack and frame, valid RBX/job and private
page mappings, DF clear, ordinary CALL/RET, no interleaved writers, and
permitted initialized UART with DLAB clear. No claim of scheduler order,
response computation, device progress, drain, host capture or Python parsing.
