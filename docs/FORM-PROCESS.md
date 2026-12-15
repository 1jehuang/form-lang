# Linux process calls from trusted Form code

`bootstrap/process.form` is Linux x86-64 host module 31. A trusted release
checker calls it with `[9999] = 31` for fixed Git and Lake checks. It adds no
command-line interface. Guest programs cannot use the host command port.
Success reports a process result, not a proof or permission to publish.

## Caller contract

Addresses are host **word indices**. Strings and byte spans use one word per
byte, each in `0..255`. Every input byte, including each string terminator,
must be in `[100000, 6000000)`.

| Word | Meaning |
| --- | --- |
| `7600` | Argument count, `1..20`, including the command |
| `7610 + i` | Pointer to argument `i`, NUL-terminated within 131072 bytes including the NUL |
| `7601`, `7602` | Stdin pointer and byte count, up to 131072 when capturing stdout or 4500000 when inheriting it. At zero length the pointer is ignored. |
| `7603` | `1` capture stdout, `0` inherit stdout. Stderr is always inherited. |
| `7604` | Result: `1` on success, `0` on failure |
| `7605` | Captured byte count, `0..1048576`. Zero on failure or when inheriting stdout. |
| `8000000 + i` | Byte `i` of a successful capture. No added terminator. |

Check `7604` before using the capture. Only the returned prefix is valid.
The module does not clear old output on failure. It preserves the request
and uses the syscall and packing ports plus scratch in `[7630, 8100)`,
`[65000, 99000)` and `[10000000, 15000000)`. Word `65` is different from
the caller's pointers: the Linux entry stub saves the **native byte address**
of the original `envp` vector there for `execve`.

## Execution and trust boundary

* Argument zero must be exactly `git` or `lake`. **The caller owns command
  policy**, including all options, revisions, paths and Lean input. Never
  construct a command or executable source from an untrusted candidate.
  A name check does not make arbitrary Git or Lake arguments safe.
* The module reads `/proc/self/environ` to EOF, not by stat size. The limit
  is 1048576 bytes including NULs. It requires a final NUL and exactly one
  `PATH=` record. Every colon-separated component must be nonempty and
  absolute, even after the first match. Each directory plus `/`, command
  and NUL must fit 4096 bytes. Set `PATH` to include the trusted Lake
  installation, for example `$HOME/.elan/bin`, before starting Form.
* The child tries `execve` in PATH order, continuing only on `ENOENT` or
  `ENOTDIR`. There is no shell fallback. It passes the original argv strings
  and the full initial environment. Kernel argument and environment limits
  still apply. Trust the environment, PATH entries and their stable targets,
  the checkout, tool configuration, toolchains and any helpers they invoke.
  This is neither executable authentication nor a sandbox.
* Stdin is a private `memfd_create` file, filled and rewound before `fork`.
  The child never consumes the parent's stdin. For capture the parent drains
  a `pipe2` pipe before waiting. An extra byte beyond the cap rejects the
  whole result. Private descriptors are close-on-exec, apart from the
  child's `dup2` destinations. The parent closes its copies on every path.
* Reads and writes handle short transfers. Reads, writes and `wait4` retry
  `EINTR`. The parent requires error-free setup, I/O and close, the exact
  child PID, and raw wait status zero. A failed redirect or `execve` exits
  the child with status 127. Nonzero exits and signals fail even if stdout
  looks valid. Only after success are captured bytes copied to the caller.
* The parent uses a 180-second monotonic deadline per invocation. It polls
  a captured pipe for up to 100 ms before each read, including the EOF
  probe, and checks for the child with nonblocking `wait4` and 10 ms sleeps.
  On timeout it refuses the result and attempts to kill and reap the exact
  child, not its descendants. This is not a real-time bound on blocking
  system calls or cleanup.

This assumes the single-threaded host, Linux procfs, open standard descriptors
and no unintended inheritable descriptors. Inherited output and other external
effects cannot be rolled back.

## Scoped checks

A scratch rebuild with module 31 and the `envp` entry stub reproduced its
own image byte-for-byte. Fixed-argument test drivers compared `git rev-parse`
and binary `git show` output with Git, and ran `lake env lean --stdin` with
valid and invalid input. Controlled fixtures exercised the exact stdin,
argument, environment and capture limits, an extra byte, malformed frames,
unusable PATH entries, unsuccessful exec, signal termination, failed wait
and repeated calls under a low descriptor limit. These are execution checks,
not a machine-checked proof of the Linux interface.
