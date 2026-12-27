# Single launch resource grant

Run `scripts/kernel/grant/build.sh OUTPUT_PATH` (existing parent directory)
and `python3 scripts/kernel/grant/test.py` from the repository root.

Send exactly nine little-endian unsigned 64-bit words then EOF on stdin:
free CPUs, free memory, free disk, min CPUs, max CPUs, min memory, max
memory, disk requested, launch overhead. Memory and disk are MiB. CPU
bounds must be ordered within 1..16, memory within 128..49152. Disk and
overhead must be positive. On success stdout contains two such words:
CPUs and memory, each as large as possible within the bounds after reserving
overhead from free memory. Failure to fit disk or either minimum, or bad
input, returns 1 without output. Only consume a complete reply on exit 0.

The caller serializes inventory through reservation, supplies accurate free
counts and overhead, and owns blocking descriptors with finite input and
reliable 16-byte output. This tool neither reserves nor authenticates. The caller must check the
launcher supports the requested CPU and memory ranges before scheduling a
guest. The usual 1..2 CPUs and 128..3072 MiB request remains valid. Higher
memory requires explicit bounds and a high-memory capable single KVM launch.
Set each minimum equal to its maximum for an indivisible paid share. For
example, 49152 MiB with 64 MiB overhead needs at least 49216 MiB free.

`RangeChecked` proves grant bounds including `reserve <= free` and
`grant <= free - reserve` under unsigned comparison and subtraction semantics.
The pinned Form architecture checks the actual range, framing loop and
publication flows against their plans when emitting the assembly set.
The catalogued Linux x86-64 entry ABI uses tenant-prefixed symbols but no
tenant policy. Close and idle are unused. The compiler, raw ABI, assembler,
linker and OS remain trusted. Tests exercise linked behavior, not a proof
of instruction execution or I/O progress.
