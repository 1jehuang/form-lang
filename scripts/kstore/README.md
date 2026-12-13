# KStore: volatile kernel word service

From the repository root on Linux x86-64 with the pinned Lean toolchain,
local `FormLang.Sys.Core` and `FormLang.Backend.X64` build outputs, Python 3.9+
and `cc`:

```sh
python3 scripts/kstore/check.py
```

Trusted ingress selects a `KStore.syscall` specialization with a tenant,
prefix length (0 to 64 words), and write permission. The caller cannot
choose that entry point or GP. Map 128 KiB of private initialized RAM at GP
without address wrap, separate from stack and code. Serialize calls and clear
rows before reassignment. The service does not provision, revoke or scrub
capabilities. There is no disk, persistence or crash recovery.

SysV signature: four `uint64_t` arguments (claimed tenant, word offset,
opcode, data), returning a two-`uint64_t` struct (success, value). Reads (0)
return the full word, writes (1) return zero data. Failure returns two zeros
and leaves memory unchanged. Only these outputs are public.

Lean checks termination, exact results and memory effects for compiled Form
ISA executions, including rejection, preservation outside the grant and
reply independence from memory outside the grant. Not a timing, speculative
execution, concurrent access or native binary proof. The runner lowers five
grants to ELF objects, links and executes them against a full-arena oracle.
Denied requests run with inaccessible arena pages and reads with read-only
pages. Negative controls weaken owner and limit checks, redirect a row,
drop a store and substitute a writable grant for a read-only one.
