# One-byte IPC on RV64

Compare **retired guest instructions per completed echo** for two named images, not
cycles, latency or general OS performance. The Sys pilot is a fixed two-peer rendezvous.
Linux pipes also involve descriptors, queues and general scheduling. Neither pilot is a
production path.

## Contract

One RV64 hart, two isolated unprivileged tasks, no shared writable user mapping.
Endpoints exist, the responder is waiting and only one request is outstanding. For every
byte 0..255 the responder must receive it in user mode and send it back. No precomputed
answer or direct cross-task user copy.

Count from the caller's send ECALL up to, but not including, its first user instruction
after receive. Include both tasks, traps, scheduling, kernel and firmware. Exclude
non-retiring exceptions, setup, teardown and test reporting. Check isolation separately.
Compare like boundaries and retirement semantics, documenting initial states, binaries,
emulator and interrupt policy. A strict win needs progress and a Sys upper bound below
the Linux lower bound for **every** admitted run. Samples and unbounded interruptions
cannot establish this.

## Sys sweep

From the checkout with Bash, Lean/Lake, RV64 clang/lld, GNU nm and coreutils, Python 3
and `qemu-system-riscv64` (or set `QEMU` to its absolute path):

```sh
cd pilot/ipc-roundtrip &&
rv64/test.sh &&
counter/run.sh
```

QEMU 11.1.4 TCG `virt`, one `rv64`, 128 MiB, no firmware or interrupts.
[Native glue](rv64/kernel.S) switches PMP addresses, saves PCs and scrubs registers. A
trap sends `a0` and waits, clobbering other integer registers. Both cross-peer loads and
stores faulted and owner words survived. After warm-up B stores and reloads each payload
privately. Each of 256 ascending echoes took **175** retirements: 177 unchained
single-instruction dispatches minus two trapping ECALLs, including both MRETs. The
independent `minstret` probe expects deltas `2 1` for NOP and trapping ECALL. The
[static check](rv64/bound.md) must agree with every trace.

ELF SHA-256 `6f8c05516c8cb5bc796b6be7e6a38e595224ef20fa38c92752c86fac12f4d2a6`. Moving
constant PMP setup to boot and pre-encoding addresses reduced 199 to 175. Only
`ipc_send` (2 × 13 instructions) comes from
[Sys](../../FormLang/Experiments/IpcRv64.lean). Lean proves payload preservation, valid
selector switch and one store, minimal for changing a memory selector. A hand-coded
`ld/xori/sd/ret` toggle measured 157 per echo but assumes a selector bit. Store
minimality is not instruction optimality or a proof of native isolation.

## Linux traces

From `pilot/ipc-roundtrip`, replay the stored traces with Python 3 alone:

```sh
for d in linux-trace/observation linux-trace/observation-repeat; do
  python3 linux-trace/count.py "$d/trace.xz" "$d/serial.xz"
done
```

For fresh data use x86-64 Linux with Arch QEMU 11.1.4 libraries, curl, tar/zstd, unzip,
GNU cpio and coreutils. `fetch.sh` verifies pinned downloads including Zig/musl. Replace
`run.XXXXXXXX` with the basename of the printed artifact directory. Use a new trace directory and
unoptimized Python for capture.

```sh
export IPC_CACHE="${XDG_CACHE_HOME:-$HOME/.cache}/formlang-ipc-linux"
linux/fetch.sh && linux/run.sh 256
python3 linux-trace/capture.py "$IPC_CACHE" "$IPC_CACHE/run.XXXXXXXX" "$IPC_CACHE/trace-new"
python3 linux-trace/count.py "$IPC_CACHE/trace-new/trace" "$IPC_CACHE/trace-new/serial"
```

Same hart type, but Debian 6.12.38, OpenSBI 1.8.1, 256 MiB and interrupts enabled. Both
boots passed the peer-write fault control and 256 echoes. The unprivileged peers share a
UID. The control expects SIGSEGV, not proof against every debugging interface. READY
alone does not prove blocking: each accepted trace shows the read pending before byte 1.
Local debugger stops bracket logging, not the interval (`0x1006ddc` to before
`0x1006de0`). Subtract four trapping ECALLs from 14,558 and 14,734 dispatches:
**14,554 and 14,730 retired**, no timer trap. Reject ambiguous or incomplete traces.
Capture rechecks the image, firmware, QEMU and initramfs hashes and uses
`-icount shift=6`, 64 MiB/file. Shift-0 `serial.txt` batch deltas (58,498, 73,187,
73,172 virtual 10 MHz ticks) include loop overhead and are not comparable.

## Conditional Linux floor

With `llvm-mc` (tested 23.1.5), check the downloaded Image against
[counted bytes and edges](linux-bound/blocks.tsv):

```sh
python3 linux-bound/check.py "$IPC_CACHE/Image"
python3 -BO linux-bound/test.py "$IPC_CACHE/Image"
```

Assume genuine pipe operations via delegated U ECALLs, little-endian RV64,
`stvec.BASE=B+0xa6efb0`, live counted bytes at `B+file_offset`, valid frames, memory and
CSR accesses, and undisturbed or faithfully resumed contexts. Nonzero `sscratch`
supplies kernel TP, `scause=8` takes the synchronous path and slot 64 fits the 128-byte
table. Ordinary dispatch through the indirect call costs 62 retirements. Caller write,
responder write and caller read give **186**. Omit the earlier responder read and
possibly later echo return. Two normal caller returns via `B+0xa6f0fa` with saved
`SPP=0` through SRET add 44 each: **274**. This reviewed argument assumes no patched
counted text, syscall substitution or skipped paths. The digest proves neither live admission nor
progress.
