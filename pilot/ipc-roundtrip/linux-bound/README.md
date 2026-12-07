# Conditional RV64 Linux retired-instruction floor

For the completed one-byte pipe round trip of `../CONTRACT.md`, **at least 186 retired kernel instructions from entry alone**, or **274** with the ordinary caller return path below. This is a conditional static result for the pinned Debian Image and named workload, not a measurement, progress guarantee, cycle bound, or comparison against all Linux implementations.

Run `python3 check.py "$JCODE_SCRATCH_DIR/ipc-linux/Image"` and `python3 -BO test.py "$JCODE_SCRATCH_DIR/ipc-linux/Image"` here. The checker pins the whole Image, compares each file offset and byte, re-disassembles with `llvm-mc` (tested LLVM 23.1.5), and walks the reviewed edges, rejecting unknown opcodes, gaps, and unvisited rows. `blocks.tsv` is the complete counted text, including compressed instructions, each counted once. The argument connecting edges to machine state is below, not a mechanized ISA proof.

## Admission (not established by the Image digest)

* Single RV64 little-endian hart implementing the listed instructions; completed transaction with fresh request and echo through the named pipe operations, not ptrace emulation, sharing, data injection, or syscall substitution. Each of the four actual read/write operations uses a synchronous U-mode ECALL delegated to S-mode. Distinct tasks can block and be rescheduled.
* At those entries `stvec.BASE = B + 0xa6efb0` (direct or standard vectored mode for synchronous exceptions), `sscratch` is nonzero kernel TP, `scause=8`. At every certified fetch virtual `B + file_offset` supplies exactly the logged image bytes. Addresses for the table comparison do not wrap. KASLR itself is immaterial if the correspondence is preserved. Alternatives, relocation, instrumentation, or live patching that alter **counted text** invalidate this certificate. Uncounted code need not be byte-identical. The cause-8 table slot is the ordinary Linux U-ECALL handler. A table of relocated pointers need not equal raw file bytes.
* Normal architectural execution: valid kernel frame, mappings, memory and CSR accesses; no injected PC/register edits, exceptional recovery that skips counted code, or fabricated returns. Interruptions or scheduling may add instructions but must preserve/resume the interrupted contexts. Successful handler dispatch is needed, not a bound on handler duration. For the extra caller return credit only, both caller operations return normally through their dispatch call's link register, with a valid saved U frame (`sstatus.SPP=0`) and legal SRET. No particular list of executed PCs or minimum timing/count is an admission premise.

## Derivation and interval accounting

The swap at `a6efb0` places nonzero `sscratch` in `tp`, taking the branch to `a6f04e`. Straight-line frame saves read `scause` into `s4`. Cause 8 is nonnegative, so `bgez` reaches `a6f0da`. The two AUIPC/ADDI pairs compute `B+0x1001220` and `B+0x10012a0`. Slot `8*8=64` is inside the 128-byte table, so `bgeu` falls through to load the handler and call it. That gives **62** retired instructions through the indirect call, excluding the faulting ECALL. An ordinary handler return resumes at `a6f0fa`, whose jump reaches `a6f106`. The saved SPP mask is zero so the branch falls through. Register restore through `sret` gives **44** more. No handler body, firmware, pipe cost, or scheduling cost is needed.

| Required ECALL | Entry credit | Return credit | Reason |
|---|---:|---:|---|
| Caller request write | 62 | 44 | Caller must return to issue its receive. |
| Responder request read | 0 | 0 | May have entered before the interval. Conservatively omit both halves. |
| Responder echo write | 62 | 0 | Must dispatch before caller obtains this echo. May return after interval. |
| Caller echo read | 62 | 44 | Interval ends at its first user boundary. |

Thus 3 entries alone give 186 > 175. With ordinary caller returns, 3 entries + 2 returns give 274. Even the caller alone contributes 212 under the latter assumptions. Do not multiply 106 by four. Retirement follows from successful execution on these architecturally necessary paths, not QEMU translation-block dispatch counts.

Observed cross-check only: in the local `echo-shift6/trace`, the first `user_ecall` at EPC `0x10035ba` was followed by all 62 listed entry PCs using `B=0xffffffff80000000`. PC agreement does not verify live bytes, prove retirement, establish every workload invocation, or discharge runtime admission. No unconditional Linux bound is claimed.
