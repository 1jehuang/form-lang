# What stands alone in the paired SERVICE image?

**The guest is freestanding. The service is not.** `paired.elf` contains a
Multiboot v1 kernel and two initial job contexts, not a persistent request
server. No guest Linux process, interpreter or shared library is required.
Today the host supplies a new patched image for each admitted pair and owns
identity, durable state, launch and response acceptance. Neither the native
`form.so` differential harness nor the host `formcheck` is the guest.

A separate [mailbox pilot](SERVICE-PILOT.md) tests post-boot serial requests
and arena reuse under TCG. The [resident kernel](RESIDENT.md) now handles
new batches after boot on a fixed ELF, including stale requests, probe faults,
slot reuse and clean shutdown. Both are distinct from the paired image.
The resident still depends on host authentication and durable reservations.

## Offline regression

From the repository root on Linux with the pinned Lean toolchain, GNU
binutils, Python 3 with SQLite, procfs and sealable memfds:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build formcheck FormLang.Backend.X64 FormLang.Sys.KGuest \
  FormLang.Sys.KAdmissionX64 FormLang.Sys.KScrub FormLang.Architecture.BootDispatch
scripts/check-standalone-boundary.py
# Alternatively check an existing unpatched template:
scripts/check-standalone-boundary.py .lake/serverless/paired.elf
```

The default temporarily links the SERVICE guest with the emitters, assembly
and linker script used by [serverless.sh](../scripts/serverless.sh). It does
not install an image, execute guest bytes, start QEMU, listen or deploy.
The existing-image mode checks that file, not whether sources still build it.
The regression pins the **unpatched** SHA-256 in the [paging inventory](../scripts/kpages/README.md),
checks header, symbol and instruction landmarks, then exercises two real
`ingress.invoke` calls with different epochs and two rejected replays. It
uses a disposable SQLite account and anchor. At `paired.bounded` it inspects
the sealed image, checks committed epoch and balance, runs the actual
`--service-wire` admission checker and intercepts the proposed VM command.
It supplies synthetic status 33 and two canonical frames plus completion per
launch, not results read from hardware. Expected: two checker calls, two
launch requests, two accepted replies (42 and 43), **zero boots**. The
mock does not test the guardian, limits, sockets, storage durability or VM.
A changed template requires fresh review, not automatic digest replacement.

## Observed linked boundary

These addresses belong to this one build. Inspect with `readelf -hlW`,
`nm -n` and `objdump -D` on the template. Decode `_start` as i386 and from
`long_mode` as `-m i386:x86-64`. The console routines are in `.data`, so
looking only at sections flagged executable misses the terminal path.

* ELF32 little-endian i386 `EXEC`, four `PT_LOAD`s and `GNU_STACK`, no
  `PT_INTERP`, `PT_DYNAMIC` or undefined symbols. Multiboot header at file
  `0x1000`, entry `_start` at `0x100010` (file `0x1010`). This is not a
  firmware reset vector. [boot.S](../scripts/formboot/boot.S) expects a
  compatible loader, flat protected mode with paging off, one CPU, usable
  memory at its fixed addresses and the required CPU and device profile.
  `cli; cld`, GDT, CR4/CR3, EFER and CR0 setup precede the far jump to
  `8:0x100049`. The kernel configures the TSS, IDT, COM1, PIT and PICs.
* `0x100116` calls `start_service` (`0x10040d`). The
  [lifecycle hook](../scripts/serverless/lifecycle.inc) clears two quota
  rows, sets each to 257 units and reserves gas plus one at epoch zero
  before dispatch. `resume` loads a job context and `iretq` enters ring 3.
  [user_entry](../scripts/serverless/payload.inc) at `0x200000` yields
  (`int 0x80`), checks inputs, calls `form_invoke`, stores the result and
  exits (`int 0x81`). These are local gates, not Linux system calls.
* Timer and synchronous traps can reschedule an existing context, not fetch
  another request. Synchronous reporting precedes retirement. Terminal
  dispatch calls `end_service` to scrub and scan 1,024 words of private data
  and stack, finish the reservation, check epoch one and reject stale reuse.
  `form_dispatch` selects a continuation or peer. A zero `next` branches at
  `0x100331` to `done` (`0x101044`), not to an intake queue.
* `done` and `failed` select DONE/FAIL strings and codes `0x10`/`0x11`.
  `finish` writes the string through COM1, then `out %eax,$0xf4` at
  `0x101068` targets the emulator debug-exit device. If execution continues,
  `hlt` follows at `0x10106a`. This is neither a shutdown guarantee on real
  hardware nor a wake-and-receive loop. COM1 polling here waits for transmit
  readiness, not request bytes.

## Where persistence actually lives

1. The Linux [endpoint and supervisor](SERVERLESS.md) rely on a trusted
   listening socket, peer credentials and account mapping. `ingress.py`
   serializes a lane and commits epoch, fuel and rate state in SQLite with a
   separate protected anchor before execution. The host epoch is **not** the
   guest's single-use slot epoch.
2. [paired.boot](../scripts/serverless/paired.py) patches two 259-word
   little-endian arrays at file offsets `0x8000` and `0x12000`: input,
   length, gas and 256 padded opcode words. Ingress supplies full gas and a
   fixed peer decrement of zero. The host seals a private memfd, checks its
   envelope and predicted receipts, then requests a fresh VM with that same
   descriptor as `-kernel`. The guarded host path owns cancellation, process
   cleanup, deadlines and capture. No persistent guest receiver is involved.
3. Host acceptance requires the debug-exit status, two ordered canonical
   UART records and `FORM BOOT DONE\n` matching the checker prediction. The
   peer must return 255. A missing receipt is not a refund. A host accepting
   multiple calls is not evidence for multiple requests per guest lifetime.

## Minimum change for a persistent standalone paired service (open)

* Specify a loader/platform contract and a real bounded receive/transmit
  interface, including authentication, ownership, framing, backpressure,
  interrupt or polling progress, timeouts and device memory access. Move
  input validation and policy enforcement inside the trusted boundary.
* Initialize once. Replace the zero-next exit with an idle/wakeup and
  admission loop. Carry per-tenant epochs, fuel and outstanding reservations
  forward, handle overflow and replay, and account for faults and cancellation.
  If guarantees span resets, provide trusted durable storage, anti-rollback
  and recovery before acknowledging work. RAM alone covers only one uptime.
* Rebuild scrubbed slots, saved frames, budgets, mappings and queue state
  before reuse. Publish a correlated completion only after safe retirement,
  handle lost replies and partial writes, and return to intake without a
  reboot. Reserve fatal-stop handling for actual fatal errors.
* Recheck linked bytes and prove invariants across arbitrary iterations,
  including interrupts, stale inputs, isolation and bounded resource use.
  The resident regression exercises distinct requests, a stale replay and
  startup fault recovery in **one** boot with no host repatching. This does
  not establish the same guarantee for the paired service.

This regression is observation, not a proof of execution or absence of all
external assumptions. For example, `KBootPages.linked_no_cross` constrains
successful modeled user walks on accepted bytes. It does not prove loader
behavior, physical device fidelity, continuous progress or persistent service.
See [service proofs](SERVICE-PROOFS.md) and [release scope](RUNTIME-RELEASE.md).
