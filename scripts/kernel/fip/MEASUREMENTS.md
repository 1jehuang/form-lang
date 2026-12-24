# FIP measurements — one development machine

These observations describe the original unweighted runtime at `c7392577`,
not the newer Form OS entrypoint, sleep/wakeup policy or service protocols.
They are not hardware guarantees. The best result here is
for a chatty pair that must wait for every reply. **Batching conventional
IPC also helps.** Consolidating a three-pass stream job did not show a
consistent wall-time improvement inside the VM.

## Timing

The [runtime harness](test/test_fip.py) checks bytes, statuses and stderr
for every measurement. On 2026-12-23 it ran on Linux x86-64 (Intel Core
Ultra X9 388H), affined to host CPU 3. The KVM launcher used 256 MiB and
one vCPU. The host was busy with other builds; affinity was not exclusive.
The figures are medians of 11 rounds per backend after one complete warmup,
rotating run order. Times include starting each process and, for Form
Kernel, preparing the image, booting, capturing the result and shutting down.
They exclude compilation and admission. No emulated times are compared.

| Checked job | Linux wall (ms) | Form Kernel KVM wall (ms) |
| --- | ---: | ---: |
| FIP test image, startup only | 0.446 | 94.075 |
| FIP 100,000 synchronous round trips | 20.350 | 115.976 |
| Two processes, setup only | 0.806 | 88.705 |
| Two processes, 100,000 synchronous round trips | 785.503 | 601.129 |
| Two processes, 100,000 items in batches of up to 64 | 14.775 | 102.534 |
| 1 MiB transform, one group | 21.394 | 127.805 |
| 1 MiB transform, three processes | 23.140 | 119.462 |

* [Ping and pong](test/AppPing.form) transfer the same 64 KiB buffer
  200,000 times. Ping writes the last byte once and checks length and that
  byte on each return. The test supervisor checks send and dispatch counts.
  This measures ownership transfer, **not** reading or copying 64 KiB per trip.
* The [process comparator](test/process.c) forks once, inherits a private
  file mapping of the same logical size and exchanges 16-byte descriptors
  over two pipes. It checks the sequence, length, sentinel byte and peer
  exit, with a separate corrupt-last-reply control. Neither design sends a
  64 KiB payload through a pipe. The comparator does not grant mutable
  ownership; physical sharing of its mapping is not assumed.
* Subtract each round's matching startup job, divide by 100,000, then take
  the median. On Linux: **199 ns** FIP vs **7,845 ns** synchronous pipes.
  On KVM: **199 ns** FIP vs **5,092 ns** synchronous pipes. The latter
  ratio is about 26× for the estimated incremental work, **not** a 26×
  application gain. Even the full ping job ratio was only 5.2× on KVM.
  The middle half of the KVM FIP differences ranged from 102 to 379 ns
  per trip. Boot jitter matters. Batches do not provide 64 independent
  synchronous replies; their amortized throughput can beat serial FIP.
* The transform applies `upper mask rot13` to bytes 0–255 repeated 4,096
  times. Both jobs use the same shell and same admitted ELF: one invocation
  with three stages, or three invocations connected by pipes. Each output
  is compared in full with a Python byte oracle. The group won 7/11 Linux
  and 5/11 KVM wall-time pairs. There was no clear VM win. The measured
  median child CPU times on KVM were 39.15 vs 42.19 ms respectively.

## Live memory

The [Linux memory probe](test/memory.py) first sends and checks 1 KiB,
keeps the chain open, then sums `smaps_rollup` proportional set sizes and
`status` page table sizes. After sampling it requires EOF and clean exits.
The table shows five-run medians, alternating order. Each separate process
runs the same admitted ELF with one relay, including its own source, sink,
runtime and address space. Grouped runs have one source and one sink.

| Relay stages | Group PSS (KiB) | Split PSS (KiB) | Group VmPTE (KiB) | Split VmPTE (KiB) |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 48 | 48 | 24 | 24 |
| 3 | 56 | 115 | 24 | 72 |
| 6 | 68 | 208 | 24 | 144 |

The group reserves 1,187,840 bytes of zero storage in the ELF (buffers,
stacks, records and alignment). Reservation is **not** residency. These
small Linux snapshots exclude kernel pipe storage and are neither peak
usage nor a Form guest memory measurement. The saving also includes avoiding
repeated endpoint and runtime instances. It does not predict memory for
large applications, arbitrary forks or Jcode.

## Reproduction

Use the [test commands](README.md#regression-tests-and-measurements). The
JSON contains per-job wall and child CPU nanoseconds, signed paired estimates
and executable SHA-256s. The recorded run used Form 0.5.0, the normal
Form Kernel build on base `e06dbd97`, and the following binaries:

```text
7c917a7500844e1cca4b412648ee735c6ede0957b09e3f325c29288095875d2d  form-fip
5098c6ed593a6e6a115cf5e94877b753a39df3bd6e3ad04b02e93d386efbb0a4  scenario
c7a472ed00c4645f2e3b66e5676a2cca29fddd655884189e3df9281d6a7b3d43  process
d044898b50f19b353d87e6865b915c372178ec357386effa94facb8c4c453d9a  form-kernel
f408b34fed6009b4d74c89cddac78eb4f8ccd80f832aa9b2468d00d0792151d9  form-kernel.elf
```
