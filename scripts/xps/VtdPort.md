# VT-d activation after a cold, exclusive handoff

[VtdPort.form](VtdPort.form) extends the [NVMe read grant](../../docs/XPS-DMA.md)
with a checked register sequence. It is **not** a PCI or firmware probe, a
userspace interface, a boot policy or a grant to turn on bus mastering. No
hardware here is qualified for use on the XPS. Form Native must still reject
DMAR for its identity-DMA path. A successful `vtPrepare` alone never authorizes
installation.

Reference: Intel *Virtualization Technology for Directed I/O Architecture
Specification*, rev. 4.1, March 2023, D51397-016, sections 6.5.1, 6.5.4,
6.6, 6.8, 6.9, 11.2 and 11.4.1 through 11.4.7. The following restrictions
are software policy, not a prediction about which units exist.

## Entry points

Only the following two integer SysV x86-64 procedures are caller interfaces.
All others depend on prior checks. Use backed, nonwrapping, disjoint spans.
The trusted platform owner supplies all arguments and keeps exclusive custody
of all pages, the hardware, and the record for the entire sequence. Neither
userspace nor a device may supply addresses, commands or status fields.

`vtPortOpen(table, tableBytes, rid, s, 160, epoch)` is private RAM only. `s`
is an 8-byte aligned, 160-byte kernel record below 2^47. Bytes 0..103 are the
exact immutable `vtPrepare` record. Offset 104 holds the immutable expected
CPU mapping address of the selected DRHD, **not** its physical address. The
remaining six u64s start at zero, are written only by the port and are never
reused. The returned value is 1 on successful preparation, 0 without writes
on refusal. The procedure runs `vtPrepare` itself, not a caller-selected root.

| Offset | Private state written on success |
| --- | --- |
| 112 | Phase 1, published last |
| 120 | Staged root PA from `vtPrepare` |
| 128 | Nonreused epoch |
| 136 | 64 shared busy-sample credits |
| 144 | Bound CPU mapping address |
| 152 | Selected DRHD base PA |

All `dmSelect` and `vtPrepare` checks still apply. Additionally require DMAR
flags zero, HAW no greater than MGAW, and this fixed register layout:

* VER `0x10`. ECAP `0xf01` means coherent legacy walks, IRO=15, no other
  features. Invalidation address at `0xf0`, IOTLB at `0xf8`. No scalable
  mode, queued invalidations, PASID, Device-TLB, or interrupt remapping.
* CAP mask `0xffffffffff80ff78`, required value `0xc0000022000200`:
  DRD and DWD set, FRO=0x22 with one fault register, only 39-bit adjusted
  width, no RWBF, protected regions or enhanced command interface. `vtDevice`
  checks ND, ZLR and MGAW. Either CM value is met with explicit invalidations.
* This excludes [SC](WlanDma.form). Its VER `0x71` cannot perform register
  invalidation. Its noncoherent, 48-bit second-stage PML4 is not a legacy
  root/context. Do not pass it to this port.

`vtPort(s, 160, epoch, rights, bar, 4096)` processes a single observation
and at most one register write. `bar` is the already-mapped, aligned CPU
page below 2^47. It must agree with **both** copies in the record. Neither
copy is dereferenced as an MMIO pointer. `rights` must be exactly 127 at
every call. The bits reattest independent conditions, not self-authenticating
capabilities. Do not start or advance if any condition is uncertain:

1. `1`: authoritative topology, fixed routing, unique RID and selected unit.
   Platform and firmware have irrevocably handed off this entire cold, empty
   unit. No other requester needs it, no prior setup or pending command.
2. `2`: all requesters quiesced and drained, bus mastering off, interrupt
   sources and MSI independently contained. No spoofing, ATS, PASID, peer,
   translated traffic or bypass. The hardware drain bits are not substitutes.
3. `4`: trusted locked UC mapping of exactly this DRHD and the specified
   register semantics, stable identity, aligned little-endian accesses and
   readbacks ordered after previous stores. No speculative or posted-write
   ambiguity. No other CPU, driver, firmware or interrupt handler may issue
   commands or modify this mapping.
4. `8`: verified WB backing and CPU/PA correspondence for the five table and
   seven DMA pages, exclusive ownership and zero aliases. No other unit may
   use these tables. Keep them pinned and unchanged, with working coherent
   walks and the required read-only/write-only permissions.
5. `16`: caller has completed a CPU/compiler publication barrier after
   `vtPortOpen` before the first MMIO access and supplies the required
   inter-batch I/O barriers and synchronization before every further call.
   The Form loads and stores are not a portable fence primitive.
6. `32`: the same protected record, immutable snapshots, fresh epoch and
   single serial caller, no rollback, concurrent calls or state corruption.
7. `64`: independent deadline, lock and fault monitoring still valid. A stuck
   register access or lost ownership needs external containment. There is no
   hardware latency or progress guarantee.

## Command order and refusal

Every batch compares live VER, CAP and ECAP with the admitted profile before
using IRO. It samples GSTS, RTADDR, CCMD and the high half of IOTLB, then
requires masked, nonpending FECTL (`0x80000000`) and FSTS zero. This last
check intentionally rejects even a nonzero unspecified FRI. Ignore only the
write-only CCMD fields and pre-completion CAIG/IAIG where appropriate.
Require RTADDR to equal the original root after phase 1. All accesses use
natural aligned widths. GCMD is write-only, never a status source.

| Phase | Required observations before the next action | Action |
| --- | --- | --- |
| 1 | GSTS=0, RTADDR=0, both invalidation interfaces idle | Write the aligned 64-bit root at `0x20`, TTM=00 |
| 2 | GSTS=0, root read back, still idle | Write SRTP `0x40000000` at `0x18` |
| 3 | Wait for exact RTPS `0x40000000`, still idle | Write global CCMD `0xa000000000000000` at `0x28` |
| 4 | RTPS, IOTLB idle, ICC clear, CIRG=CAIG=01 | Write global IOTLB with DR+DW, high dword `0x90030000` at `0xfc` |
| 5 | RTPS, CCMD still complete, IVT clear, IIRG=IAIG=01, DR+DW retained | Write TE `0x80000000` at `0x18` |
| 6 | Both global completions retained, wait for exact TES+RTPS `0xc0000000` | Publish phase 7 and return 2, no MMIO store |

This uses the section 11.2 aligned-dword option to leave IOTLB bits 31:0
(RsvdP) untouched. No address operand or PASID invalidation is applicable.
The fixed GCMD words are valid only because all retained status bits are
zero. No command is reissued while waiting. A return of 1 is pending, not
permission to start DMA. Busy samples share the same budget, the 64th busy
sample latches failure. This is an observation bound, not a clock timeout.

**Any zero means stop and quarantine**, even a stale call. Bad outer record
shape, wrong sealed epoch and nonactive phases refuse quietly. Failures after
that gate store terminal phase 8, never clear FSTS, disable translation, free
pages or try a fallback command. A command may still complete after failure,
especially TE. Keep the endpoint disabled, hold all resources and escalate to
the trusted owner. Do not roll back, retry, reset the record or resume a
failed sequence. Return 2 is only a point-in-time translation confirmation.
Live fault handling after activation, recovery, interrupt isolation, revocation,
drain on teardown and physical qualification remain external obligations.

## Evidence

[VtdPortPlan.form](VtdPortPlan.form) connects all ten procedures and five
cuts to Form flows. Nine laws quantify over handler interpretations and
observations, not a hardware simulator. `vpSeal` binds publication to the
builder result. `vpLegacy`, `vpLease`, `vpIssue` and `vpIdentity` restrict
admission, ownership and live identity. `vpSample` ties the ordered reads and
fault gate to the root. `vpInstall` and `vpInvalidate` restrict writes and
success to the guarded command order. `vpRetire` relates poll consumption,
terminal failure and the sole confirmation path. The laws assume faithful
reads, branches, calls and stated handler preservation, not actual hardware
correctness, world ownership, or a proof of all code executing in time.

Check `./form --check scripts/xps/VtdPort.form` and the normal
`python3 -B scripts/xps/test_platform_io.py` gate. Negatives repin source,
rewrite implementation and plan together for all nine laws, and flip DW in
the linked IOTLB store. The guest-only [VtdPort.inc](VtdPort.inc) uses a
private page and scripted register acknowledgements. It checks guards, exact
writes, preserved bytes, faults, stale grants, all four timeout sites and
an independent walk of the activated grant. Never run the observer on the
host. Synthetic RAM is evidence about the code, not Intel hardware behavior.
