# M4/M5: concurrent execution of lowered x64 bodies

`FormLang.Backend.X64.TsoRefine` gives a forward simulation, not just a byte
check. Import it directly. The native machine consumes one `XInstr` at a
time from each CPU's remaining list. `Run` chooses a CPU for each retirement
or FIFO flush. It does not consult source operations, an SC schedule, or a
source program counter.

## What is proved

* `Entry` relates initial memory, register homes, buffers and CPU indices,
  and requires each entire CPU body to equal `TsoCheck.lower` of its thread.
  This is concatenation of the real `lowerB` outputs. `issue_sim` inverts
  these outputs with the `X64Proof.lowerB_*` lemmas.
* `local_sim` gives either an unchanged source thread and unchanged memory,
  or one `Sys.Tso.TStep`. Scaled LEA writes R14 and stutters. `Phase` then
  remembers that R14 holds the effective address. The following MOV uses
  that register, not the source address operand. A load samples memory and
  the newest matching buffered value **at MOV**, not at LEA. Stores enqueue
  at MOV. MFENCE needs an empty queue. Flush removes the oldest entry even
  mid-operation or after the code ends. The proof maps every queue entry to
  its byte address and proves forwarding and publication commute with this map.
* `simulate` lifts this to all finite prefixes on any finite CPU list with
  arbitrary interleavings. `Related` preserves the entire projected memory,
  each mapped register, queue order and remaining code phase. `progress` and
  `maximal_done` rule out unfinished stuck executions. `finished` transfers
  a drained native result to source `Final`.
* `Entry.decode` gives exact byte length and instruction-by-instruction
  decoding at `bpos` boundaries for admitted images. `repaired_sc` combines
  that fact for the **same** CPUs with a matching final `SC.Runs` from
  `SC.Repair.build`'s repaired threads. `compiled_sc` works with admission
  directly. These corollaries require initially empty buffers. This is not
  equivalence to the unrepaired concurrent program.

## Numeric and model boundary

Supported operations are `basic` word loads, stores, fences, immediate moves
and addition with successful register allocation. R15 holds a common 8-byte
aligned base `g < 2^64`. Word `a` denotes the flat cell at `g + 8*a`.
Native arithmetic and MOV data writes reduce modulo `2^64`. `Safe` checks
only source-reachable heads: all eight addressed bytes must fit, store and
forwarded/read data must fit, and addition must not overflow. `safe_of_check`
can discharge these obligations by bounded source enumeration. Naturals model
registers and cells, not a global finite-bit state invariant. The general
prefix theorem permits preloaded matching queues, so their well-formedness
as hardware words/addresses would be an additional initialization obligation.

This is a word-cell WB TSO model, not execution in the sequential `XSt`
model. No translation, canonical-address faults, mixed widths, locked RMW,
subtraction, branches, fetch, code mutation, wrapper, ABI, ELF or hardware
conformance theorem. No converse simulation, fairness or liveness claim.

## Controls and audit

`SB.compiled` instantiates actual lowering at base 4096. `SB.fenced` excludes
both R8s reading zero for **every** completed fenced execution. `SB.witness`
constructs a run where both read one, with CPU 1 flushing between CPU 0's
LEA and MOV. `SB.deletion` checks the exact CPU 1 lists before and after
removing just its MFENCE. `SB.mutant` constructs the now-possible both-zero
run, drained with both memory cells equal to one.

Run `lake build FormLang.Backend.X64TsoRefine`. `#print axioms` on the
simulation, progress, finality, decoding, SC and SB theorems reported only
subsets of `propext`, `Classical.choice`, `Quot.sound`.
