# Kernel fixture checks

Run from a trusted checkout on x86-64 Linux with 4 KiB pages, the pinned `./form`,
project Lean/Lake on PATH, Bash, GNU binutils and coreutils, cc and Python 3.11+.
VM checks use `qemu-system-x86_64`. [Serverless](../docs/SERVERLESS.md) covers the
full gate. Individual tests below do **not** add syscalls to that service. See also
[allocator boot](#allocator-boot), [scrub](kscrub/README.md),
[socket rehearsal](../docs/SERVERLESS.md#socket-activation) and [Form Kernel tests](../docs/RESIDENT.md#package-and-media).

Link the [Form-built objects](form_objects.py), never the independent Lean references
in `reference/`. KClone, KProcess, KOwnedMap, KStore, KJournal, KBuffer and KPacket
compare both canonical Form ISA and complete x86-64 ELF objects, including any
deliberate mutants. Different ISA operands can share an x86 register. The
[shared kernel leaves](kernel/objects.py) and admission also require a full ELF
match and [Lean contracts for the emitted ISA](kernel_artifacts.py).

Guard pages and whole-arena oracles test native integration. ISA proofs alone do not
validate x86 execution, concurrency, physical isolation, progress or timing.
For all calls, trusted code authenticates identities and selects the entry, grants
and GP. Protect scratch, code, stack and metadata. Provide a SysV stack aligned to
16 bytes before calls with space for the return address, six saves
and any interrupt frames. Use aligned, initialized, mapped, nonaliasing ordinary RAM
without wrap. Serialize through return against readers, writers, scheduling and
interrupts. Quiesce and scrub before reuse.

## Paired image

Use the matching trusted `formcheck` and `.lake/serverless/paired.elf` from
`scripts/serverless.sh`. These checks read the file without booting it:

```sh
elf=.lake/serverless/paired.elf
python3 scripts/kpages/check.py "$elf"
python3 scripts/kpages/test.py "$elf"
scripts/kinvoke/check.sh "$elf"
lake build FormLang.Backend.X64Receipt FormLang.Sys.KBootQuota FormLang.Backend.X64DistanceResume
scripts/check-proof.py FormLang/Backend/X64Receipt.lean
lake env lean --run scripts/kreceipt/Test.lean "$elf"
bash scripts/kbootquota/check.sh "$elf"
lake env lean scripts/kdistance/Check.lean
```

**Pages.** [The unpatched template](../config/service-platform-v1.json) is 105,836
bytes, SHA-256 `583088f231ac1b479f028ffdd746107b2d4659f4fc031f17b7311d5be1ae2ccc`.
[check.py](kpages/check.py) pins a masked copy of the ELF and passes the original to
the Form checks ([KPagesEnvAccept](../FormLang/KPagesEnvAccept.form),
[KPagesGenSpans](../FormLang/KPagesGenSpans.form)). Neither half suffices. Reject nonzero status, check after
patching, use only that immutable snapshot. For new builds independently review
`readelf -lW`, `nm -n`, boot/resume and offsets. Never learn pins from candidate bytes.

| Job | Root file | Root physical | Data physical | Stack physical | Job physical | Data VA |
|---|---|---|---|---|---|---|
| A | 0x4000 | 0x103000 | 0x107000 | 0x108000 | 0x109000 | 0x201000 |
| B | 0xe000 | 0x10d000 | 0x111000 | 0x112000 | 0x113000 | 0x202000 |

Each masked region covers four table pages, 259 input words and the job's CR3 at +8.
Lean checks every table entry and CR3. Default mode is **not** job validation.
[KBootPages](../FormLang/Sys/KBootPages.lean) confines each successful modeled CPL3
translation to public RX `0x200000` or private RW/NX data and stack (`0x204000`). Assume
faithful loading, correct root selection, NXE, static four-level paging, no stale
translations, DMA or external changes. This concerns architectural byte walks, not
supervisor copies, live RAM inspection or side channels.

**Reporting.** [Receipt](../FormLang/Backend/X64Receipt.lean) checks 519 bytes across 12
spans including headers, branches, trace, console and slot identities. Require `accept`
before interpreting. Timer and yield are silent, abort and invalid both report zero
status/value, malformed exits fail. For ordered A then B exits each row contains three
lowercase 16-digit hex fields each followed by space, then LF. With DONE this queues 119
bytes assuming exclusive initialized COM1 and eventual readiness per byte. Debug OUT
16/17 means host exit 33/35, not proof of serial delivery.

**Quota.** [KBootQuota](../FormLang/Sys/KBootQuota.lean) starts with loaded gas words,
not the template's sentinel values. The modeled lifecycle succeeds exactly when both
are ≤256.
Clear 14 accounting words, reserve and dispatch slot zero for A then B (not atomic),
charging `gas+1` against 257 each. Either retirement order scrubs 1024 words before
finish, checks `(phase,epoch,charge)=(0,1,0)`, rejects stale reserve and dispatches
zero. Tests exercise dirty memory and compare linked call sites. This is neither host
fuel nor a physical meter.

**Distance.** [KDistance](kdistance/Check.lean) checks equal lengths through 31 bytes
including empty, with one whole opcode per XOR bit, low bit first. `ab55/a0ff` costs 16
and returns 7. Resume results require preserved live registers, flags, input and
translation, not guaranteed rescheduling.

## Admission and process state

Some runners overlay local `.olean` files. Prebuild these imports, including
[X64Reference](../FormLang/Backend/X64Reference.lean) for the native and device
fixtures below. `scripts/check-serverless.sh` already builds it.

```sh
lake build FormLang.Backend.X64Reference FormLang.Sys.ByteMem FormLang.Sys.Tlb \
  FormLang.Sys.KClone FormLang.Sys.KReady FormLang.Sys.KStore
bash scripts/kadmission/check.sh
scripts/kclone/run.sh
scripts/kproc/check.sh
scripts/kowned/run.sh
scripts/kprocess/check.sh  # append kvm only with authorized /dev/kvm access
```

After the admission check, to keep both slots for tenants 0 and 12345:

```sh
d=$(mktemp -d)
mkdir "$d/reference"
lake env lean --run scripts/kadmission/emit.lean "$d/reference" 0 12345
python3 -B scripts/kadmission/objects.py "$d" 0 12345
```

* **[Admission](kadmission/objects.py).** Link `"$d"/kadmission_*.o` from the
  [Form template](kadmission/transition.form.in). Call
  `kadmission_T_B_OP(epoch,amount,word_zero)` (`T` = tenant 0..65535, `B` = slot).
  Third argument is a byte pointer to 720960 protected words, not a row. Word 60
  holds `64+4*T`. At `262208+7*T` initialize immutable capacity and two
  zero `(phase,epoch,charge)` triples. For slot 0/1 repeat the same epoch and positive
  amount across reserve, dispatch, finish. Launch only after successful dispatch.
  Acceptance returns 1 with three nontransactional stores. Rejection returns 0
  unchanged. Finish releases charge and advances epoch. Never recycle retired max epochs
  or identities.
* **[Clone](kclone/kclone.h).** `scripts/kclone/run.sh OUTDIR 268439552 16384` emits
  only `form_kclone.o` (decimal byte GP, word capacity). Arguments: child, parent,
  count, child end, parent end in GP-relative words. Require both complete arenas within
  capacity and disjoint including slack, even for count zero. Rejection precedes arena
  access. Success copies only the requested child prefix. Clear slack before
  publication. No register, pointer or page-table relocation.
* **[Process table](../FormLang/Sys/KProcess.lean).** Protect words 60..167. Zero four
  records `[ready,phase,generation,status]` at `80+4*i`. `kp_stageN` reserves the next
  generation. Pass the expected generation first, then source limit to finish or status
  to leave. Only `ready` ignores both arguments. `finish` copies eight words from 128 to
  `136+8*i` before publication, requiring a source limit from 136 through destination
  start. Clone failure frees the slot but consumes its generation. `leave` records zombie
  status. Successful nonblocking `reap` frees the slot and delivers word 61, read before
  another wait. `ready` reports live slots. Generations reject stale calls, not
  impersonation.
* **[Owned map](../FormLang/Sys/KOwnedMap.lean).** Zero PTEs 8..23, reverse owners
  32..47 and epochs 48..63. `issueN/revokeN(pid,index,frame,epoch)` binds PID 0/1 to
  frames 64..71 and 2/3 to 72..79, index 0..3. Issue needs free PTE and frame. Revoke
  checks both directions and consumes a distinct frame epoch. Max retires the frame.
  Logical ownership and MFENCE do not invalidate hardware translations.
* **[Related-job boot](kprocess/fixture.inc).** One trusted family only. A parent clones
  its 512-word data page plus supervisor image before child publication. Independent
  stacks and mappings, volatile records, one authorized eight-byte reply, live wait,
  status 42, one reap and stale PID/map rejection must yield separate `F P W B A` lines,
  DONE and exit 33. Not POSIX fork, networking or permission to copy between tenants.

## Storage and transfer

With the [prebuilt imports](#admission-and-process-state):

```sh
python3 scripts/kstore/check.py
python3 scripts/kjournal/check.py
python3 scripts/kbuffer/check.py
python3 scripts/kpacket/check.py
scripts/kpartition/check.sh
```

* **[KStore](../FormLang/Sys/KStore.lean)** specializes a 0..64-word prefix and write
  permission within 256 volatile rows. `(owner,offset,op,data)` returns `(1,value)` on
  read 0, `(1,0)` on write 1, otherwise `(0,0)` unchanged.
* **[KJournal](../FormLang/Sys/KJournal.lean)** replaces one authorized home write.
  Append private address, data and atomic valid flag (initially durable zero) after
  16384 home words. Supply absolute word `64*owner+offset` and value. Persist
  **after every phase**: address, data, publish flag, replay to home, clear flag. Never
  acknowledge or advance on barrier failure. After storage settles, recover by replay
  then clear, persisting each. Trust only authorized logs. Cuts may tear one non-marker
  word, not reorder persisted phases or corrupt neighbors. Publication commits the new
  value. Forked file tests with flush/fsync are not power loss, disk validation or an
  account anchor.
* **[KBuffer](../FormLang/Sys/KBuffer.lean)** packs 256 bytes after reserved/free words
  per job. Require sum below `2^64`. `(op,offset,value)` returns byte+1 on read 0 or
  write 1. Malformed calls refund once and disable. Disabled/rejected returns zero.
* **[KPacket](../FormLang/Sys/KPacket.lean)** copies a complete 1..1500-byte frame
  between distinct tenant pages only when declared length equals trusted actual length
  and fits both installed windows and live read/write credits. Credits are prefixes, not
  debits. Zero revokes. Return delivered length or zero. A guarded mutant intentionally
  faults. [KPartition](../FormLang/Sys/KPartition.lean) checks destination extent
  against a DMA grant and compares shuffles of completed calls on disjoint receive
  pages. Shared ingress cannot alias either. The model excludes instruction races and
  hardware IOMMU enforcement.

## Serial fixtures

Run `scripts/kserial/test.sh` and `scripts/krx/test.sh`. The [builder](kserial/build.sh)
assembles [TX](kserial/tx.form) and [RX](krx/rx.form), rejects relocations and checks
all `.text` bytes against Lean `Target.image` before use. The injected mask faults
must also fail that comparison. Standalone TCG guests, not host ports or paired UART
replacements. Assume exclusive initialized 16550 COM1, DLAB clear, permitted access and
stable readiness through transfer. RSI is a poll budget, never a deadline. Zero means no
polling.

* TX takes a byte in RDI. RAX 1 means queued, 0 timeout. Expect `00` through `ff` and a
  forced-busy negative control.
* RX returns R8 = 0 timeout, 1 byte in RAX, 2 line error (LSR bits 1..4 or 7 take
  priority). After `a5` send u16le length and 0..256 bytes. Reply: u8 status, u16le
  count, payload only on success. Oversize returns 3 before payload. Exit 33 means
  report completed, not RX success. Injected mask errors test the harness, not hardware
  faults. The frame uses up to 258 RX calls (1,000,000 polls each) and 65,536 TX polls
  per byte.

## Allocator boot

With long mode and NX under QEMU TCG, `cmp`, awk, grep and sed, run
`scripts/formboot/test.sh`. It checks linked functions in ELF64 and the Multiboot ELF32
conversion, boots fault and spinner cases, then requires altered copies to fail.
For individual runs:

```sh
lake build FormLang.Sys.KCarveX64 FormLang.Backend.X64DispatchPlans
d=$(mktemp -d)
python3 -B scripts/kernel/objects.py "$d" Carve Dispatch
mv "$d/carve.o" "$d/payload.o"
scripts/form-boot-x64.sh "$d/payload.o"
bash scripts/formboot/qemu.sh "$d" spinner
```

Use only the checked [allocator](../FormLang/KernelCarve.form) and
[dispatcher](../FormLang/KernelDispatch.form). This fixture is not the
[paired service](../docs/SERVERLESS.md). The runner compares **all** COM1 bytes and
exit 33, not just `FORM BOOT DONE`. Each row exposes the job VA, vector, error,
page-fault CR2 or zero, RSP and four state words. Faults test peer and supervisor
protection, NX, text writes, I/O, malformed yield, guard and invalid opcode. The
survivor must finish. Mutations expose a peer, share stacks, lose R12 or change linked
bytes.

### Trace a handoff

1. [Boot](formboot/boot.S) starts CPL3 at `0x200000` (public RX), CS/SS `0x23/0x1b`, flags
   `0x202`, RSP `0x205000`, R12 = A/B data `0x201000/0x202000`, other GPRs zero.
   Separate roots map private RW/NX data and guarded stack at `0x204000`, no peer. Both
   share supervisor-only identity aliases in the first 2 MiB.
2. [Fixture](formboot/fixture.inc) calls SysV `form_carve(cursor,remaining,bytes,out,flag)`.
   Except `bytes`, arguments index data words 0..3 by VA/8 (GP zero). Cursor and output
   hold byte addresses. Requests 24/41/40 from 64 and 16/81/80 from 96 test fit,
   rejection and exact fit.
   [Guarding the cursor load](../FormLang/Architecture/BootCarve.lean) saves one
   instruction and load on misses, ties on hits.
3. `int $0x80` yields, `int $0x81` exits. Each 16 KiB job record begins with token, CR3,
   peer, data alias, data VA and remaining ticks. TSS.RSP0 points to its end. Entry
   verifies CS, CR3 and the 176-byte frame. Only normal selectors, in-text RIP and
   in-stack RSP (top allowed) permit resume. User faults retire without retry. Kernel
   exceptions, NMI, double fault and machine check are fatal.
4. `form_dispatch(current/8,peer/8,token,next/8)` stores the record address for
   resumable jobs, zero otherwise. Prefer runnable peer, then token, else stop. Assembly
   reloads CR3 and RSP0, clears data selectors, restores GPRs and uses IRETQ.

Only IRQ0 is unmasked (PIT divisor 59659, PIC vector 32). Three deliveries retire the
spinner without refill on yield. The test checks in-service status, loop RIP and
increasing R13 while B completes. Missing EOI stalls after one tick, a fourth tick fails
comparison. No response or scrub on exhaustion in this allocator fixture. Assume
responsive UART, finite kernel paths and interruptible user code. Delivered IRQs bound
neither time nor instructions. This is single-CPU integer-only test evidence, not
isolation or fairness proof.
