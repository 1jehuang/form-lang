# Linux implementation boundaries

For commands see [the host guide](FORM-HOST.md). The following contracts
concern individual layers, not execution of the entire Linux binary.

## Emitting a module

`./form --check FormLang/EmitLinuxModule.form` checks the construction.
[emit_linux_module](../FormLang/EmitLinuxModule.form) combines assembly
placement, `Image`, `ELive` and arithmetic assumptions with a source `MRun`.
It derives `LRegular` on a **constructed** field image and applies
[linux_module](../FormLang/LinuxTrace.form). A silent trace reaches the
return slot with the source result, **before** RET. This is forward simulation,
not a cycle bound, divergence reflection or unique inverse decoder.

- `EEmit` maps canonical four-word records to five packed words. `EUnpack`
  recovers fields including padding. Use `EPow` (`e_powers`) for binary
  weights, not just the scaling and increment properties. Register `r < 27`
  lives at signed displacement `8*r - 96` within a 216-byte bank. Branch
  patches use the target minus next RIP at byte 20 of a 40-byte slot.
  A self-jump is `-20`, not zero. The emitter cap of 131072 slots fits rel32.
- The [emitter](../bootstrap/linux.form) fills each slot with five eight-byte
  NOPs, then overwrites whole words. Instead of short jumps over unused
  words, execution falls through complete instructions. The host must
  support the exact 3–8 byte `0F 1F /0` forms in
  [LinuxBytes](../FormLang/LinuxBytes.form) as no-ops without memory access.
  [LinuxMachine](../FormLang/LinuxMachine.form) requires 40 bytes for
  `LRun`. Its `LPad` rule consumes one of those encodings without changing
  the state or scratch registers. The fallthrough rule needs an empty
  remainder. A length check alone cannot discharge it.
- `EAdmit` covers supported instructions, live singleton values, safe
  arithmetic, in-range addresses, quiet stores and signed reach at reachable
  prefixes. For the physical interpretation use modulus 2^64, correct base
  and arena registers and immutable code. Natural ADD needs a bound.
  SUB uses a borrow mask to saturate. MFENCE is sequential here.
- Slots 7–19 use guest memory `[0x18000000,0x20000000)`. Host slots from
  20 also see that memory, starting their arena at `0x10000000`.
  [Events](../FormLang/EmitLinuxEvents.form) distinguish a bad address
  (offset 365, no access) from host store 9999 (writes then dispatches at
  offset 384). Guest stores never request host commands.

The model consumes fields, not physical x86 fetches. It does not derive the
actual [emitter](../bootstrap/linux.form) loop, decimal parsing, all slot
validation, final ELF writes, loading, entry, stack, RET, handlers or syscalls.
See [LinuxExample](../FormLang/LinuxExample.form) for a constructed client.

### Checking the rebuilt host

The [row check](../scripts/check-linux-rows.py) compares the `enN` constants
in [EmitLinuxRows](../FormLang/EmitLinuxRows.form) with `bootstrap/linux.form`.
It runs in the m1 gate and rejects a build if:

- an `ebXX` or `enN` constant does not denote its name;
- a modelled literal is missing from `linux.form`;
- a new template-sized literal appears without a row.

Constant membership cannot detect a row in the wrong slot. After
`PATH='' ./form --bootstrap build`, run the following in a checkout:

```sh
python3 -IB scripts/check-linux-image.py build/form3
python3 -IB scripts/test-linux-image.py build/form3
```

1. The [readback adapter](../scripts/check-linux-image.py) requires the
   pinned ELF and the adjacent `form3.isa` from the same rebuild. It checks
   the runtime prefix, module entries, return cells and resource table.
   For every instruction in modules 7–63 it checks register displacements,
   immediates and signed branch, trap and dispatch offsets against the ISA
   record and file position. All other bytes must match across instances of
   each of nine shapes, counting guest and host stores separately.
2. The adapter quotes those observed bytes as Form fields with parameters
   for the checked operands. [LinuxImage](../scripts/LinuxImage.form) applies
   the execution proofs at those streams, including both branch outcomes,
   bad addresses and dispatch. Changing **every** `JZ` to `JNZ` preserves
   the field checks and uniformity but fails the Form proof. A change to
   just the last branch slot's padding fails the uniformity check.
3. For [profile replay](FORM-LANGUAGE.md#checking-a-system-against-an-architecture),
   relocation probes locate the comparison in module 62. Removing the probes
   must recover the entire original module. [ProfileImage](../scripts/ProfileImage.form)
   binds the length test, initial cursor, comparison, increment and both
   failure targets to that rebuild. [ProfileReplay](../FormLang/ProfileReplay.form)
   proves in the scalar ISA that a different length, or a differing byte at
   any in-range position, forces the module return PC. An earlier mismatch
   may already have stopped the scan. The proof starts at the respective
   guards. It assumes the host supplied the lengths and unpacked spans at
   the stated addresses. It does not prove file I/O, the packing devices,
   the caller's handling of a return or the raw external implementations.

The release, host pin, empty-`PATH` and distribution checks run readback on
their own rebuilds. This evidence is specific to each image. The Python
framing, field extraction and quotation are trusted, not a Form proof of
the emitter loop on arbitrary input. The 93 literals in
[linux-rows-unmodelled.txt](../scripts/linux-rows-unmodelled.txt) still have
no Form row. Pinning the runtime prefix does not prove its behavior.

[LinuxHwRow](../FormLang/LinuxHwRow.form) defines per-row contracts.
[VLink](../FormLang/VLink.form) supplies image assembly lemmas. These
contracts do not establish validator acceptance for the production emitter.

### Measuring profile replay

Set `host` to the compiler path and `out` to a new, empty directory for
each run. Use the same kernel sources, CPU and full approval string. Time
the second command, not the full kernel build. Compare both the report and
every assembly file.

```sh
pin=$(sed -n 's/^string modules "\(.*\)"$/\1/p' scripts/kernel/Build.form)
env -i "$host" --assembly-set --architecture "$pin" scripts/kernel/Entry.form "$out" >"$out.log"
```

On one Core Ultra X9 388H logical CPU, the `d38664725` host took 107.20
and 110.69 s, versus 82.43 and 83.02 s for `d995bbf33` (old, new, new,
old). Mean wall time fell 24% and peak RSS rose by 892 KiB. All 128
assembly files and the entire report, including 25 assumptions, matched
byte for byte. These are observations for this workload, not timing bounds.

## File publication and reboot

[Module 20](../bootstrap/files.form) uses host cells 50000–50004 for mode,
path, buffer, byte limit or exact length, and width (1, 4 or 8). Cells
50005–50007 return success, count and diagnostic. The ordinary limit is
8 MiB. Width 0 is reserved for the kit's packed octets, including a possible
partial final word. Only modes 2 and 5 at word 5100000 accept the 36 MiB
wire limit. The private codec probe can also read up to 20 MiB at 26000000
in mode 2. Kit output staging and readback start at words 10000000 and
15000000 respectively. Ordinary calls keep their original scratch spans.
Paths need a NUL within 4096 bytes and a
basename of 1–255 bytes. Inputs must be regular files.

| Mode | Operation |
| --- | --- |
| 1 / 2 | Read, following / not following the final symlink. Cell 50008 flags initial ENOENT only, still a failed read. |
| 3 / 4 | Publish 0600 data / 0700 executable by same-directory `renameat`. |
| 5 | Create 0644 file only if absent, `renameat2(RENAME_NOREPLACE)` only. |

[FileRead](../FormLang/FileRead.form) requires matching identity, exact
length and successful close before delivery. [FileFlow](../FormLang/FileFlow.form)
models the first failed guard, not a made-up result for a later syscall.
Diagnostics 1–3 concern request/path/span, 4–5 input, 6 parent/target, 7
exclusive staging, 8 write/mode/fsync, 9 readback/close, 10 changed entries,
11 rename. The stage must match device, inode, size, mode and every byte.
Comparison includes the final partial or padding word. A write count alone
cannot establish equality.

[FileHandoff](../FormLang/FileHandoff.form) derives the result from ordered
observations, call and representation contracts, a distinct sibling and the
next-stage implication. [FileImage](../FormLang/FileImage.form) adds the
four-byte chunk and cursor assumptions. [handoff_reboot](../FormLang/HandoffReboot.form)
fixes the [ELF reference](FORM-ELF.md) **before** seeing the candidate. Supply
byte radix 256, lowering, successful capacity guard, inspected metadata and
modeled effects. Success identifies candidate, stage, pin and installed
bytes and transfers a generation claim proved of those bytes. Failure keeps
the old entry, including absence. It says nothing about booting an old file.

Use private stable paths, a trusted parent, nonaliasing scratch and
unambiguous local rename. Cleanup may fail. If initial stage stat fails
after exclusive creation, cleanup relies on stable paths rather than an
identity check. This does not prove real syscall delivery, packing, randomness,
termination, power-loss safety or a transaction over multiple files.
See [positive cases](../FormLang/FileClients.form) and [refusals](../FormLang/FileReject.form).

For the frozen core's ELF command, the [legacy result](M1-IO.md#ordinary-linux-command)
replays the actual mode-3 syscall arguments, mapped bytes and raw returns.
It links the read occurrences and the compiler's submitted bytes to the
public name at every syscall cut. The local storage contract is explicit.
This is not a proof of Linux itself or of mode 4 or 5 in their full callers.
The [Python reference adapter](M1-IO.md#independent-qemu-adapter) is a different publisher.

## Git and Lake calls

The [registered native certificates](RUNTIME-RELEASE.md) do not call these
tools. [Module 31](../bootstrap/process.form) is a trusted service for the
legacy live proof interfaces, not a CLI. Write 31 to cell 9999. Inputs
occupy host word indices `[100000,6000000)`, one byte per word.

| Cells | Contract |
| --- | --- |
| 7600, 7610+i | 1–20 arguments including `git` or `lake`, pointers to strings ≤131072 bytes including NUL. |
| 7601, 7602 | Stdin pointer and size. Ignore pointer at size zero. Maximum 4500000 bytes with or without capture. |
| 7603 | 1 captures stdout, 0 inherits it. Always inherit stderr. |
| 7604, 7605 | Success bit and captured length ≤1 MiB. Only on success use that prefix at 8000000, without NUL. Old data may remain. |

The caller fixes **all** options, revisions, paths and Lean inputs. The
single-threaded host needs open standard descriptors and no unintended
inheritable ones. Cell 65 saves the original native `envp` byte address.
`/proc/self/environ` must end in NUL within 1 MiB and have exactly one
`PATH`. Every component must be absolute, nonempty and fit 4096 bytes with
slash, command and NUL. `execve` inherits the environment and tries the next
entry only on ENOENT or ENOTDIR. There is no shell fallback or sandbox.

The child receives a rewound private memfd. Only after the complete stdin
write may the host reuse that buffer for captured stdout. The parent drains
stdout before waiting, handles short I/O and retries interruptions. Setup,
I/O, close, exact PID and zero wait status must all succeed. A 180-second
monotonic deadline triggers refusal and attempted kill/reap of that child,
not descendants. It cannot bound blocking syscalls or roll back effects.

For [live witnesses](../bootstrap/lake.form), the caller also checks that
the exact receipt occupies the final complete line of stdout. An empty
success, truncated receipt, wrong witness or trailing message fails. After
a nonzero Lake exit, the host can relay up to 131072 bytes of captured
diagnostics to stderr; it never returns those bytes as a successful receipt.
