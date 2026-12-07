# Isolated IPC on RV64 `virt`

This is a bootable **two-task kernel**, not a general-purpose operating system. The Sys kernel policy is `FormLang/Experiments/IpcRv64.lean`: synchronous register delivery and endpoint selection. `rv64/kernel.S` supplies the trusted machine-mode trap entry/return, register scrubbing, PMP programming, and the two user test programs. No filesystem, arbitrary process creation, preemption, Linux ABI, or hardware latency guarantee is claimed. None of this pilot is added to the production dependency graph.

## Reproduce

1. Read `CONTRACT.md` for the workload definition and acceptance criteria.
2. Run `rv64/test.sh` with Lake, RV64-capable clang/lld, GNU nm, and `qemu-system-riscv64` available. `QEMU=/absolute/path` also works. This checks both denied access and successful delivery, then prints the ELF hash and the full round-trip instruction-count histogram.
3. From `linux/`, run `./fetch.sh && ./run.sh 256` on a compatible x86-64 host. See `linux/README.md` for the pinned distribution, firmware, toolchain, and results. These batch timer readings are diagnostic only.
4. `counter/run.sh` is an independent emulator sanity check: the delta between adjacent counter reads enclosing a NOP is 2; replacing the NOP with a trapping ECALL and reading immediately in the trap handler gives 1. The Sys trace contains no guest measurement instructions.

## Results and scope

* **Proved in Lean:** `switch_run`, `switch_spec`, and `switch_store_lb` show that the compiled Form ISA handoff preserves the payload, switches a valid selector, and uses one store. Every ISA competitor changing that memory-resident selector needs at least one store. Keeping the selector outside memory would be a different ABI. The proof does not cover all native trap code or establish minimal total instructions.
* **Observed:** every one of the 256 byte values completed a round trip on QEMU 11.1.4. Moving constant PMP permissions to boot and precomputing PMP address encodings reduced the complete interval from 199 to 175 retired guest instructions (24 fewer, 12.1%). The optimized ELF has SHA-256 `6f8c05516c8cb5bc796b6be7e6a38e595224ef20fa38c92752c86fac12f4d2a6`; an independent run on QEMU 11.1.2 produced the same hash and counts. Both peers' attempted reads and writes into the other private region faulted; owner data survived. This is not a proof against all adversarial programs.
* **Observed on Linux:** replaying both bounded traces in `linux-trace/` gives 14,554 and 14,730 retired instructions for byte 1, from caller send ECALL until return from caller receive. The responder was already waiting. Against Sys at 175 for that byte, these Linux runs executed 83.2 and 84.2 times as many guest instructions. This compares a specialized rendezvous to Linux pipes, not identical ABIs, latency, or general kernel throughput. See `linux-trace/README.md` for firmware, memory, and virtual timer differences.
* **Static Sys check:** `rv64/bound.py` independently computes 175 on the linked ELF with an opaque payload and checks it against every trace. The machine and initial-state preconditions and trust boundary are in `rv64/bound.md`.
* **Open:** a guaranteed win over Linux for all admitted starts, physical hardware latency, and whole-kernel optimality. Linux uses general-purpose pipes, virtual memory, firmware, and normal interrupts. The Sys kernel uses fixed peers, PMP, and synchronous direct handoff with interrupts disabled. Do not divide Linux virtual timer ticks by Sys retired instructions.
