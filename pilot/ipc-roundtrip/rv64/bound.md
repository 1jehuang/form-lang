# Warm Sys echo: static contract

[Run the sweep](../README.md#sys-sweep) or
`python3 pilot/ipc-roundtrip/rv64/bound.py ELF` with GNU nm. [The interpreter](bound.py)
follows linked bytes from `a_send` to before `a_return`. All nonzero registers start
opaque, including the payload in `a0`. It rejects unknown control or address
dependencies, unsupported instructions, unexpected memory accesses, wrong return context
or failure to echo through B. The result is **175 retirements** for every byte, counting
MRET but not trapping ECALL.

Required entry state:

* One hart, identity-loaded image, immutable code and region table, accessible RAM, bare
  translation and unrestricted M-mode memory. A is at `a_send` in U mode, selector zero.
  B resumes just after `b_reply`.
* Two writable 4 KiB NAPOT PMP entries initially allow A's RX code and RW data. No other
  entries, interrupts, debug events, DMA or competing harts interfere.
* U ECALL enters M at direct vector `trap`. Only MPP matters in MSTATUS. MRET returns to
  U.

Trust the ELF decoder and restricted RV64 semantics. Agreement with QEMU tests the
model, not boot establishment, arbitrary hardware or Linux.
