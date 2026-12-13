# M5 native dispatcher execution to finite boot histories

## Delivered proof

`FormLang/Architecture/BootNativeExecution.lean` closes the **sequential low-VA
native dispatcher body to finite-history** seam. It imports the selected
production dispatcher through `BootExecution` and `Backend.X64DispatchLow`.
It does not assume an `Isa.Step` for any native call.

* `call_agrees` takes any supplied `XSteps Dispatch.body 0 t 11 v n` and
  `Low.Entry t`. Native determinism identifies that supplied run with the
  low-address execution witness. Its entire word-indexed physical memory is
  exactly `(BootExecution.evaluate (Low.view t)).1.mem`, not an independently
  chosen abstract post-state. The evaluator cost is exactly the selected
  dispatcher's branch-sensitive `BootDispatch.price`.
* `count_mapping` proves `n = evaluatorCost.get .instr + 4`. Native body counts
  are eight instructions on the zero-peer path and nine on the live-peer path.
  The corresponding abstract instruction components are four and five. These
  are instruction/resource counts, not hardware cycle bounds.
* Native `evaluate` executes the actual `exec1` prefix, load/test decision,
  and branch-specific suffix. `evaluate_sound` proves its `XSteps` run without
  translation assumptions. `evaluate_agrees` proves that **every** supplied
  completed body run has that same complete native machine state and count.
  `Low.Entry` is needed for the boot memory specification, not for the
  executable interpreter's native-step soundness.
* Native `setup` puts word-indexed current/peer slots in RDI/RSI, the resume
  token in RDX, and the result word index in RCX. `setup_abi` covers both caller
  slots and every keep/retire choice. `setup_memory` preserves all memory.
* Native `frame` runs the native evaluator and decodes its **actual native
  returned word** for the next caller. No predetermined alternation is used.
* The operational `execution` constructor requires only initialized live slots,
  per-call `Low.Entry`, and an active finite prefix. It computes ABI arguments,
  native body calls, memory-preserving setup, and returned-token dispatch.
  `Active` forbids another call after zero but allows the final call to return
  zero. Retirement choices remain the external `keep` schedule.
* The general `History` interface also accepts independently supplied native
  runs and explicit call-boundary protocol facts. `History.execution` constructs
  `BootProgress.Execution` using the actual `BootExecution.evaluate` output and
  cost at each native input. `output_memory` transfers all memory observations
  back to the supplied native outputs. Scratch register views need not agree
  with source scratch registers, and no full source/native register equality
  is claimed.
* `History.returned_token`, `peer_preserved`, `bounded_wait`, `terminal`, and
  `retired_stays_retired` state their conclusions over the actual native
  inputs, outputs, and callers. A live job is called now or at the next call
  when that next call exists. A zero native result is equivalent to both native
  job slots being zero. A retired job cannot be resurrected by later calls,
  including calls whose peer was already retired.

## Native environment and remaining boundary

`Low.Entry` explicitly requires R15 = 0, distinct current/peer indices, and
permitted low-address identity TLB hits for the scaled current, peer, and
result addresses. Store translations require cached D. This excludes page-table
A/D writes during the proved body and makes the physical-memory footprint exact.
The model uses natural-valued data, as does `X64DispatchLow`. It does not add a
word-truncation theorem. No cache-state or translation-latency cost is equated
with the instruction counts.

For the general native `History`, native setup, returned-word decoding, and
per-call translation admissibility are explicit protocol premises. The
higher-level `BootNativeStop.drive` constructor instead takes live initial slots,
initial `Translation`, a `keep` schedule and fuel. `input_entry` proves the
required hits inductively, since each branch preserves R15, the TLB and all
permission context used by `Low.Hit`. This is not cache immutability.

`count_spec` computes a prefix through the first zero result, inclusive, capped
by fuel. `History.two_retirements` proves a second retirement ends the history,
even after arbitrarily many intervening yields. `History.zero_requires_two`
proves the converse. `stopped` characterizes strictly early exhaustion of work:
there are two distinct retirement requests with the second strictly before the
last fuel slot. A run using all fuel may still return zero on its last call.

## Wrapped calls and deployed site

`Backend.X64.Dispatch.Low.wrapped` in `X64DispatchWrapper.lean`
executes the selected native wrapper, including six actual pushes, GP setup,
the selected body branch, and six pops. It proves the saved return word is
unchanged and has a permitted translation. `XSteps` ends at RET. The projected
return uses `exec1 .ret` for RSP and the checked stack word for RIP. The proof
requires permitted identity hits and exclusion of all dispatcher arguments
from the save and return frame. It does not require incoming R15 to be zero.

`BootWrapped.Calls.refines` handles every supplied execution to that RET,
including its exact count: the abstract count plus 17, hence 21 or 22 before
RET. `Calls.execution` derives the M5 history while allowing unrelated memory
to change between calls. Only the two live slots need survive that interval.
The ABI, permissions, first caller, nonzero continuation and returned-token
selection remain explicit premises of this general interface.
`BootWrapped.realize` supplies witnesses from the body driver for all keep
schedules and fuel values, assuming initial slot and stack permissions and
DF clear. These witnesses can reset non-slot memory between calls. They are
not a continuous hardware trace. `wrapped_trace` warms both stack pages and
checks the concrete counts `[22,22,21,21]` with nonzero incoming GP.

`PairedImage.accept` checks the 39 bytes from file offset `0x1310` up to
`0x1337` separately from the 73-byte dispatcher text. `BootCallSite.linked`
decodes the fixed SERVICE slice and identifies the relative CALL target
`0x100640`, return PC `0x100326`, resume `0x100337` and done `0x101044`.
`BootCallSite.execute` derives shifted ABI arguments, the pushed return PC,
wrapper execution, translated result reload, TEST and JZ outcome. It assumes
correct incoming job pointers, resume argument, supervisor stack, DF and
identity hits. The dispatcher uses the selected `XInstr` image, with byte
decoding checked independently by `Dispatch.decoded`.

`BootImageEntry.histories` constructs a wrapped history for any admitted
paired image, schedule, fuel and incoming GP sequence. The witness takes the
first job's checked CR3, cold caches, supervisor mode and the second PT_LOAD
word projection. Five distinct write translations populate stack, slot and
result entries. Each has a three-read supervisor huge-page walk at index zero
on every level. These offsets are identical under normalized and literal
addressing. The proof checks A/D updates and retains both image-supplied live
tokens. Each call has the operational body's input memory and actual result,
plus the linked dispatcher RIP, caller GP and exact wrapper cost.

This is a witness for a specific initialization policy. It does not establish
that the deployed assembly performs those five write translations, nor does
it substitute write translation requests for actual stores or interrupts.

Still open: derive those preconditions and the inter-call rely from actual
interrupts, loader execution, instruction fetch, CR3 transitions and the
remaining assembly. The fixed ELF envelope and CPU mode are external. This
is not a guarantee for arbitrary loader layouts or concurrent interrupts.

## From a normalized interrupt to CALL

`BootInterrupt.first` starts with an admitted paired ELF and the supervisor
preparation above. `install` models hardware/stub delivery of a normalized
vector, error and five frame words on the first job stack. It sets the known
user CS and current job, not the peer pointer or CR3 check operand. Those
follow from `BootImageEntry.metadata`. User GPRs, DF, IP, SP and SS are inputs.
`save_correct` executes all 15 native pushes and proves the saved values,
frame location, CLD result, preserved control fields and unchanged live slots.
`operand_hits` covers the frame, current and metadata operand addresses.

`handler` projects the CS, frame and CR3 guards, the timer budget, user
continuation validation and SERVICE classifier. `guards` proves that a failed
guard cannot reach CALL. `timer` requires a positive word-sized budget for
ordinary decrement, since DECQ on zero wraps. `issue_frame` carries both slots
through the actual return-word push. `dispatch` connects this projection to the
admitted dispatcher and its post-return branch for either job.

The 237 bytes from `timer_gate` to the start of the previously checked CALL
site are pinned in `PairedImage.accept`. `saved_bytes` connects the 23-byte
save sequence to both encoders. The gate stubs are covered below. Other instructions in this new region are
**pinned, not individually decoded and simulated**. Comparisons and the budget
write use an identity-mapped data projection, not an execution of every x86
cache effect. Controller delivery and EOI remain external.
Trace and end-service are explicit `Hook` contracts, not verified hook bodies.
The regression supplies identity hooks and checks all saved GPRs, expiration,
yield/exit/fault classification, boundary values and rejected CS/RSP/CR3.
This establishes slot protection within the modeled handler, not across all
possible intervening activity or an actual interrupt-to-interrupt trace.

## Gate delivery and normalization

`BootGate.run_correct` connects `Sys.X86Trap.deliver` to the normalized
interrupt input for either paired job. It decodes the immediate pushes and
forward jumps from the admitted timer, yield and exit stubs. Exit falls
through to CLD. `normalized` proves full projected state equality, including
unaltered words outside the frame. The slot-addressed model stores user RSP
in eight-byte units. Its projection scales that value back to bytes, so this
bridge requires an eight-byte-aligned user RSP. The lower-level interrupt
classifier still covers arbitrary saved stack values. `BootGate.first`
composes this with the admitted first job and the dispatcher entry proof.

`BootIDT.selected` derives the targets of vectors 32, 128 and 129 from the
paired IDT setup. Admission fixes the writer and initialization code, IDTR,
and the zero upper halves that the writer does not overwrite. The model
projects the four MOVW stores, loop and final gate writes. It checks the IDTR
limit, kernel selector and supported no-IST gate attributes. Software INT 32
from ring 3 is rejected. `BootIDT.first` feeds the selected handler PC to
`deliver` and connects the decoded stub to first dispatch.

## Task register and stack selection

`BootTSS.installed` projects the pinned LGDT operand, GDTR, selector, available
64-bit TSS descriptor, three base-field patches and successful LTR. The
hidden task base is `0x1010c0`. `BootTSS.selected` reads the selected job's
CR3 and derives its stack top and restore address from the paired resume
instructions. `resume_stack` proves that writing the eight little-endian bytes
at the unaligned `TR.base+4` gives the correct RSP0 for either job, regardless
of prior TSS contents. `write_frame` protects every byte outside that range.
`BootTSS.first` follows the first-job jump and feeds the actual readback to
`BootIDT.invoke`, without an input hypothesis on the user state's RSP0.
The regression starts with an invalid zero RSP0, selects jobs A/B/A, checks
neighboring bytes and rejects a busy, short or wrongly based task descriptor.

This does not simulate every startup instruction. The environment supplies
successful installation and access, unchanged descriptor and stack metadata
between resume and delivery, valid segment state, the incoming vector and
origin, user selector, successful
hardware delivery, supervisor translation context and hook contracts. Faults
during hardware pushes and exception stubs with error codes remain outside.
The regression checks all seven normalized words and rejects an independently
mutated timer jump even without relying on the enclosing ELF acceptance pin.

## Linked return and suspended frames

`BootRestore.execute` checks the SERVICE return slice at file offsets
`[0x135c,0x1383)`. It checks the segment-reset prefix, decodes the fifteen
POPs, skips the two vector/error slots and decodes IRETQ. The proof uses the
slot-addressed `X86Trap` semantics. Successful segment loads are external.
This model checks supervisor CPL and canonical RIP, not every possible IRET
fault or descriptor check. Returning RSP through the slot projection needs an
eight-byte-aligned user value.

`delayed` only requires retention of the twenty consumed words, not the
current registers, vector, error or unrelated memory. `roundtrip` connects
admitted first-job gate delivery to that result. `dispatch_retains` discharges
both tenants' frame conditions through the return-address push, wrapped native
dispatch and result reload. When a timer leaves the only live job runnable,
`timer_return` proves selection of that same job, 21 instructions to RET and
restoration without an assumed intervening frame equality. This composes
execution slices. It does not execute every instruction between the result
branch and the return slice.

`BootInterference.lean` proves `Interval.retained` for any finite sequence of
completed dispatcher calls, completed low-address resets, other-job saves,
register-only changes and disjoint word writes. This covers **only** the
listed operations. It does not prove that all future interrupts or memory
writes fall in the interval relation, or that the job will be scheduled again.

`BootGuestReturn.pause_trace` derives a guest pause from the timer and
return proofs. For each of the 68 linked body instructions it identifies the
instruction at the returned byte RIP and supplies the live registers and
carry/zero flags. The standalone sentinel RET is excluded because the linked
body continues into the result wrapper there. Caller obligations include the
pre-interrupt guest projection, a correct resumed translation and unchanged
payload. The zero cost on `Guest.Resume.Trace.pause` counts guest instructions
only, not elapsed time or supervisor work. The regression checks all 68 sites
and rejects a noncanonical return PC.

## Resumed memory under a checked switch policy

`BootResumeMemory` starts from `Admitted`: the normalized ready tables and
PSC/TLB invariants, CPL3, PKRU read access for key zero, and no global entry
at the data-page VPN. `guest_initial` proves this for the generated guest
input with the checked normalized table image. `round_spec` switches to the
other job with a flushing MOV CR3, allows any finite list of actual low-VA
loads and stores (including faults), switches back, and issues a data-page
read translation. The proof derives the exact four-level leaf, a usable
TLB hit, equality of the whole private region and reestablished admission.
`Rounds.safe` iterates the result. Neither hit nor post-switch memory equality
is supplied. `resume_chain` applies it to the first-job timer interface. `resumed`
constructs the memory part of `Guest.Resume.ResumeAt` for either tenant.
`after_switch_return` supplies a bounded guest receipt for a switch before
body execution given a valid guest entry, live CPU frame and completed tail.

The policy uses the `X86` table-word projection. The read translation is an
explicit warmup, not an assertion that the hardware or handwritten assembly
prefetches that page. Register setup, literal loader state, concurrent DMA and
the connection from this memory schedule to continuous paired CPU execution
are still separate obligations. The ELF tests check three peer slices per
job, all 256 payload words, and two controls: an obstructing global entry and
read-disabled PKRU. Run `scripts/check-boot-refinement.sh` from the root.

## Acceptance regression and trusted assumptions

`scripts/BootNativeExecution.lean` starts with `Low.warm`, whose three native
loads warm Low's concrete cold identity page tables, then initializes both
live slots with machine stores. The driver stops after four calls with fuel six.
The caller list is `[false, true, false, false]`, actual returned tokens are
`[token true, token false, token false, 0]`, native instruction counts are
`[9, 9, 8, 8]`, and abstract instruction components are `[5, 5, 4, 4]`.

The regression checks initial cached-translation certificates, both caller slots, a nonzero peer, a retired peer, exact evaluator-memory
agreement, actual returned-token selection, bounded waiting, retired-peer
preservation, no resurrection, final retirement of both slots, unrelated memory,
rejection of a wrong first result, and rejection of a fifth call after zero.
Finite translation certificates are checked with `decide +kernel`. General
claims use determinism and induction rather than exhaustive concrete execution.

Run from the repository root with the Lean toolchain on `PATH`:

```sh
lake build FormLang.Architecture.BootGuestReturn
python3 scripts/check-proof.py FormLang/Architecture/BootNative{Execution,Entry,Stop}.lean
python3 scripts/check-proof.py FormLang/Backend/X64{StackLow,DispatchWrapper}.lean
python3 scripts/check-proof.py FormLang/Architecture/Boot{Wrapped,WrappedEntry,CallSite,ImageEntry,Interrupt,Gate,IDT,TSS}.lean
python3 scripts/check-proof.py FormLang/Architecture/Boot{Restore,Interference,GuestReturn}.lean scripts/BootNativeExecution.lean
lake env lean --run scripts/BootNativeExecution.lean .lake/serverless/paired.elf
```

The script audits the transitive axioms of the bridge, native evaluator,
history construction, progress/retirement lemmas, concrete initialization,
translation certificates, and regression history. Only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` are allowed. No new axioms or
`sorry` are introduced. The proof module and regression passed on 2026-12-12.
