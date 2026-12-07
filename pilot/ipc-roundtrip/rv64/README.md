# Two-endpoint synchronous IPC pilot

Run `pilot/ipc-roundtrip/rv64/test.sh` from the checkout (or set `QEMU` to
an absolute qemu-system-riscv64 binary). Requires local Lake/Lean, clang with
RISC-V and LLD. The test generates, links and boots a fresh ELF. No firmware,
network, disk, root privileges or hardware board is required.

Contract: one QEMU `virt` hart at bare-metal reset, writable PMP with at least
two 4 KiB NAPOT entries and all unused entries disabled, no interrupts, no
DMA, one trusted M-mode image and two fixed U-mode peers. The ECALL ABI takes
one word in a0, blocks the caller until its peer sends, and resumes with the
received word in a0. All other integer registers are clobbered. Private data
survives the switch. No general scheduler, asynchronous queue, or timing claim.

`IpcRv64.send` switches the memory-resident endpoint selector and leaves the
payload in `a0`. There is no queued message or kernel inbox copy. The existing Sys compiler
and RV64 lowering generate that code. Native assembly handles trap CSRs, saved
PCs, PMP and register clearing. The labeled fault continuations and the
terminal report are test instrumentation, not a general fault recovery API.

Isolation setup initializes two private owner words to 123. Each task attempts to
load and overwrite the other word with zero. The trap checks U origin, exact
load/store access-fault cause, PC and target address. Both owners check the
original value after the peer's store attempt. A warm-up rendezvous runs these
probes and leaves B blocked on reply before the measured sweep.

## Observed cost under `../CONTRACT.md`

On QEMU 11.1.4, TCG `virt`, `-cpu rv64`, 128 MiB, one hart, no firmware and
machine interrupts disabled, all 256 byte values echoed correctly. Each full
interval cost **175 retired guest instructions** for ELF SHA-256
`6f8c05516c8cb5bc796b6be7e6a38e595224ef20fa38c92752c86fac12f4d2a6`.
The previous binary at `b91d5ec` (SHA-256
`e06db547ab6e648698465ceadc281b54be54b367a6722ece14b9ab3fc557458b`)
needed 199 on the same emulator. Programming the common PMP permissions only
at boot and loading linker-encoded per-task addresses saves 24 instructions
per round trip; each handoff still writes both PMP address CSRs before MRET.
These are 256 successive warm rendezvous in ascending byte order, not samples
from arbitrary machine states. B stores and reloads the received byte in its
private page before returning it. The loop and result check are outside.

`count.py` uses external QEMU tracing with one instruction per translation
block and block chaining disabled. There is **zero guest counter overhead**:
no CSR reads, guest marker instructions, or sampling interrupts. Host logging
is expensive and host time is not measured. Start at the dispatch of `a_send`
(the caller ECALL), stop immediately before `a_return` (first caller instruction
after MRET). Both complete M-mode trap paths, both MRETs, and the responder's
U-mode load/store and control flow are included. Each interval had 177 dispatch
records. Two are synchronous ECALL exceptions which did not retire. The parser
checks both exception PCs, causes and both trap entries, rejects unexpected
events and repeated dispatches, and subtracts those two exceptions, not MRETs.
This retirement reconstruction is specific to this successful no-interrupt
straight-line/branch workload and QEMU trace semantics, not a general QEMU PMU.
The script prints emulator version and ELF digest on every run.

Not a cycle count, physical-board test, universal bound, Linux comparison,
or formal proof of kernel isolation. No change to production APIs or axioms.
