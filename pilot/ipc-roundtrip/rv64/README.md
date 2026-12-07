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

`IpcRv64.send` selects the peer, deposits the message in kernel memory, sets
the running endpoint and loads the delivery register. The existing Sys compiler
and RV64 lowering generate that code. Native assembly handles trap CSRs, saved
PCs, PMP and register clearing. The two labeled fault continuations and the
terminal report are test instrumentation, not a general fault recovery API.

Acceptance requires a U-origin load access fault at each expected PC with the
other task's data address in mtval, both tasks accessing their own data, B
receiving 41, and A receiving B's reply 42. Unexpected traps, a wrong payload,
a missing fault, a hang, or missing UART success line fail the run.
This is an observed machine integration test, not a proof of noninterference.
