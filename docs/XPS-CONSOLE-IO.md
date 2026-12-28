# Diskless console device binding

The self-contained firmware image does not require an emulator debug console,
burst port or exit device. Its four telemetry adapters are silent. This is not
a display driver. The existing [EFI test transport](XPS-LINUX.md) keeps the
original supervisor, telemetry and VM exit behavior.

## Link contract

In a trusted, private `guest_build.snapshot` tree `root`, first complete the
normal verified production build. With `work` a separate empty directory:

```python
flat = efi_kernel.supervisor(root / '.lake/serverless')
bound = console_io.bind(root, work, flat)
```

`flat` must be the fresh immutable 3 MiB image based at `0x100000`, including
zero BSS. The seal and linked-image checks are prerequisites, not properties
inferred from an 81-byte match. [The binder](../scripts/xps/console_io.py)
returns new bytes or fails. It never opens a supervisor file, edits a
published artifact or certifies a new ELF under the original output proof.
The firmware link and handoff must use the returned image, including the
unchanged bytes outside `[0x5b0,0x601)`. Payload transport and launch checks
are separate from this device proof.

## Exactly what changes

Offsets are hexadecimal, relative to the low image. Each OUT or REP OUTSB
becomes two single-byte `90` NOPs, not `66 90`. No instruction moves.
There are eleven `e6 e9` instructions, one `e7 e8`, one `f3 6e` and one `e7 f4`.

| Adapter | Half-open offsets | Output instructions removed | Console result |
| --- | --- | --- | --- |
| `putByte` | `5b0:5c1` | four OUT8 `e9` | RET with RAX = zero-extended EDI |
| `burstBytes` | `5c1:5c6` | OUT32 `e8` | RET with RAX = zero-extended EDI |
| `debugBytes` | `5c6:5de` | three OUT8 `e9`, REP OUTSB | RET with RAX = unsigned input EDX shifted right 8, RDX = `0xe9`, DF clear |
| `kHalt` | `5de:601` | four OUT8 `e9`, OUT32 `f4` | CLI retained, IF clear at fallthrough, RAX = `min(DIL,126)+1`, RDX = 126 |

`debugBytes` no longer reads the stream. RSI stays unchanged and RCX holds
zero-extended input EDX instead of the exhausted count. Both are caller-saved.
Callers must not depend on the old stream side effects, volatile registers or
arithmetic flags. The returning adapters preserve IF. Only `debugBytes` clears
DF. The unchanged `bootStop` at `0x100601` is `f4 eb fd`: HLT, then jump back
to HLT on a wake that resumes with context preserved. No host exit is requested.

## Evidence and assumptions

[ConsoleIo.form](../scripts/xps/ConsoleIo.form) gives each instruction sequence
one ordered description with two encodings. The original must reduce to the
actual imported `EntryImage` tape at its `GatePC` address. The console encoding
changes only the four kinds of output instruction. Its register and control
projection is checked against the results above, including the composed halt
loop. The memory, preserved registers and port trace are an arbitrary unchanged
frame. This does **not** reuse the VM print/IO proof for different bytes.

The ISA preconditions are successful Intel 64 long-mode steps from the named
entries, ordinary register and flag semantics (Intel SDM Vol. 2), executable
immutable code, valid return stacks and permission for CLI and HLT. There is
no interfering fault or state change. CLI does not rule out NMI or reset. No
wake, timing, hardware conformance or whole-system absence of I/O is claimed.

The small trusted host boundary slices the immutable images, compares both
outer spans byte for byte and quotes the actual addresses and both sets of
octets as `XTape` literals. It stages the snapshot imports, pinned proof and
[fixed acceptance root](../scripts/xps/ConsoleIoCheck.form) in `work`. Form
must check all sites, the stop continuation, address bounds, equal extent and
the exact transition for any common prefix and suffix. The binder requires
each receipt and rechecks the staged evidence and production input pins.
The digests identify reviewed inputs. They do not replace checking the terms.

Run `python3 -B -m unittest scripts.xps.test_console_io` for an inert fixture
and rejection tests. These include a changed candidate before return, a
different original tape, a shifted cut, changed surrounding bytes, an incorrect
ABI and missing evidence. To replay a completed private link, run
`"$root/form" --check "$work/ConsoleIoCheck.form"` with the staged imports
and generated `ConsoleIoBytes.form` still present.
