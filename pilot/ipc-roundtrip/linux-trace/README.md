# Linux pipe round trip: observed retired guest instructions

| Cold boot | Input byte | Single-instruction dispatches | Non-retiring ECALLs | Retired |
|---|---:|---:|---:|---:|
| observation | 1 | 14,558 | 4 | **14,554** |
| observation-repeat | 1 | 14,734 | 4 | **14,730** |

Replay the bounded QEMU traces and guest transcripts without an emulator:

```sh
cd pilot/ipc-roundtrip/linux-trace
for d in observation observation-repeat; do python3 count.py "$d/trace.xz" "$d/serial.xz"; done
```

For another cold boot follow `../linux/README.md` to fetch and run its 256-round workload. From this directory pass the cache path, the resulting artifact directory and a **new** output directory:

```sh
python3 capture.py "$IPC_CACHE" "$IPC_CACHE/run.XXXXXXXX" "$IPC_CACHE/trace-new"
python3 count.py "$IPC_CACHE/trace-new/trace" "$IPC_CACHE/trace-new/serial"
```

The kernel, BIOS, QEMU and initramfs are SHA-256 checked before boot. This uses the same QEMU 11.1.4, RV64 CPU and single `virt` hart as the RV64 Sys pilot. Unlike that pilot this guest has 256 MiB, OpenSBI 1.8.1, Debian Linux 6.12.38, two pipes, full Linux process/scheduler and pipe semantics, enabled interrupts, and `-icount shift=6,align=off,sleep=off`. Shift 6 is a laboratory clock choice to limit idle/spin tracing, not a conversion to hardware cycles. Exploratory shift-0 traces reached file limits and were not counted. A first-round exploratory trace showed that READY did not ensure the responder had entered its first read.

## What was counted

The local GDB stub gates logging around the end of READY and the second receive. No boot trace is generated. Debugger stops are outside the measured interval. `one-insn-per-tb on` and `log exec,nochain,int` expose each hart dispatch and trap. Output size is capped at 64 MiB per file. Dynamic scheduling may change the count or lead to an unaccepted trace. The repeat capture also checked the debugger's PC at each stop.

Disassemble `workload_main`, `responder`, `read`, `write`, and `__syscall_cp_c` in the pinned static `init` to check the PCs. Both traces show the responder entered its request read before the send and had not returned. The caller's first successful echo and increment precede the byte-1 write. The counted half-open interval starts at the caller's write ECALL (`0x1006ddc`), includes the responder read return, user byte load and reply, and ends before the caller executes the `ret` immediately after its read ECALL (`0x1006de0`). The return through musl to the caller-specific read site disambiguates shared syscall PCs. All guest instructions throughout that interval are included except faulting ECALLs. No timer or other trap was observed inside either accepted interval. The parser refuses unrecognized events, stopped TBs, repeated dispatches or a truncated suffix rather than counting ambiguous dispatches as retirements. Both guests passed the isolation control and echoed all 256 bytes correctly.

These are observations, not a distribution, Linux lower bound, Sys upper bound, cycle measurement, or universal comparison. The sampled Linux environment and initial states are not identical to Sys. No production changes or new axioms.
