# What the installed supervisor proof checks

The ordinary [host build](../scripts/kernel/build.sh) checks the **same**
linked supervisor in three applications before publishing it: the installed
program, its initialization of page tables, and the launcher-to-guest
composition. The last conclusion is
[`ZenOS h s`](../scripts/kernel/access/ZenWorld.form). It extends
[`YieldOS h s`](../scripts/kernel/access/YieldWorld.form),
[`QuestOS h s`](../scripts/kernel/access/QuestWorld.form),
[`ParadeOS h s`](../scripts/kernel/access/ParadeWorld.form),
[`OrbitOS h s`](../scripts/kernel/access/OvenWorld.form),
[`NexusOS h s`](../scripts/kernel/access/NexusWorld.form) and
[`MappedOS h s`](../scripts/kernel/access/MapleBase.form), retaining
[`WorldOS h s`](../scripts/kernel/access/LandingWorld.form) and
[`WholeOS s`](../scripts/kernel/access/InstalledOS.form). Here `h` and `s`
are particular ordered collections of checked code and operands for the
Linux launcher and guest, respectively, not quantifiers over possible
operating systems. The results are about Form's single-vCPU machine,
**not** arbitrary behavior of an x86 processor, KVM, a Linux application
or a device.

## What follows without a successful-run assumption?

* **Loading and decoding.** The loader [`geStart`](../scripts/kernel/access/GlobalBase.form)
  places the quoted loadable image, including the boot bytes, supervisor
  text at `0x10000c`, read-only and initialized writable data, and zero-fill.
  Prior RAM, registers and auxiliary state need not be zero. For the installed
  text, [`VrLoaded`](../scripts/kernel/access/InstalledPure.form) also works
  at any origin in the model, with arbitrary surrounding RAM. The bytes
  determine the entire emitted image, not just its length or a checksum.
* **A real prefix in the model.** With [the reset port](../scripts/kernel/access/EntryProgram.form)
  and interrupts off, startup goes from the loaded entry through the two
  mapping loops, control-register and descriptor setup, the long-mode
  transition, 33 interrupt gates and the call into `kernelStart`. It runs
  the first compiled prologue and argument spill. [`VhBegan`](../scripts/kernel/access/ScopeStart.form)
  gives a successful length and a common end state for the run with the
  checks removed and its checked counterparts. [Readback](../scripts/kernel/access/InstalledHandoff.form)
  includes the saved argument, stack and frame pointers, control state and
  mapping data. This is an existence proof of reaching that point, not
  an assumption that a trace reaching it was supplied.
* **Every finite horizon.** The [permission-erased machine](../scripts/kernel/access/ScopeRuntime.form)
  fetches from its own current RAM with `gvAll`. For any initial configuration
  and requested tick count `n`, [`vsScan`](../scripts/kernel/access/ScopeBase.form)
  computes an index `j ≤ n` on that execution. The test is on the **pre-state**
  of the issue, including the effective address, direction and byte count,
  with the interrupt path selected before ordinary dispatch. It is not a
  test on a post-state or on the nearest preceding call to a guard.

  - `j = n` exactly when there is no refusal in those `n` ticks.
  - For **every** prefix of length `i ≤ j` the guarded and unrestricted
    histories agree. Their transfers satisfy the permission and live
    mapping traces. If the image was loaded initially, these histories
    also agree with the linked metered run, and the text is still loaded
    and decodes to the same image at every such endpoint.
  - If `j < n` there is a nonempty denied request at `j`. The checked
    run stops with a fault, preserving the pre-issue machine state. Every
    horizon greater than `j` reports that same first refusal. The proof
    **does not** assert that the unrestricted run stops or is safe after
    that point. See [`VsRange`](../scripts/kernel/access/ScopeSafety.form).

This distinction matters: a proof that the checked dispatcher blocks a
straddling read is not a proof that the executable can never attempt one.
The scanner is a total Form function with a proof for arbitrary horizons,
not a deployed runtime interposer or an exhaustive enumeration of runs.

## From the launcher to the first guest access

The [launcher argument](../scripts/kernel/access/Host.awk) comes from the
normal build's `form-kernel`, `.host.work` and `.host.model` products. It
covers 16,940 linked sites (74,107 bytes) at `0x401000` in 38 units. The application
uses the actual instructions of [`vmLoad`](../scripts/kernel/Seal.form)
from the return of `sealProfile` with result one. It is **not** a proof
of reaching that cut or of `sealProfile` accepting precisely the intended
files. The [input](../scripts/kernel/access/LockBase.form) requires
byte-valued RAM, the two live arguments in their slots, the frame and
stack pointers and the caller's saved return address. The file-backed
segments of the measured ELF must be present, the target mapping freshly
zeroed, and file, destination and frame disjoint and nonwrapping as in
[`LaxRoom`](../scripts/kernel/access/LatchBase.form). These are hypotheses
about the host before any transfer, **not** assumptions about what was
copied.

* [`installedLift`](../scripts/kernel/access/InstalledLift.form) uses
  the stored program headers, not a supplied table of transfer results.
  Form checks the little-endian offset, physical address and length at
  each of the four rows. The RX load includes the Multiboot header.
  [Linked execution](../scripts/kernel/access/LaunchFlight.form) checks
  displacements, stack words, both outcomes of the loop, four physical
  calls, the raw copy routine, and return to the saved caller. There are
  166 modeled steps: 11 to start, four iterations of 38 and three to
  leave. Each forward `REP MOVSB` is one completed modeled transfer,
  not a hardware cycle or a proof about partial progress after a fault.
* The [copy law](../scripts/kernel/access/LiftResult.form) gives byte
  equality with the segment loader including the gaps and zero-fill.
  [`lwRun`](../scripts/kernel/access/LandingRun.form) uses the finite
  guest view of the **returned** RAM for the reset, page tables, first
  compiled entry and subsequent permission histories. It does not invoke
  the segment loader again. Host code is linked independently of mutable
  data. The result assumes the stated machine, including no interfering
  interrupt or other concurrent writer during this copy. It does not
  prove Linux mapping, KVM setup, an x86 implementation of the model or
  loading an arbitrary ELF.

[KVM CPU setup](../scripts/kernel/Vcpu.form) uses the supported CPUID
entries, not the host CPUID instruction or a fixed v2 identity. The
[dispatch plan and mask law](../scripts/kernel/tenant/LaunchCheckVcpu.form)
check the two ECX paths under stated read, branch and store rules. Leaf 1
requires RDRAND independently of the optional bits and stores the input
masked by `40982201` (hex). Extended leaf `80000001` keeps only bit 0.
These paths are tied to `vrFeatures` by the [launcher profile](../scripts/kernel/tenant/BanksProfile.form).
This does not prove the KVM capability table, instruction behavior or
agreement between physical processors. The loader result above begins at a
different cut. [Guest probes](DISTRIBUTIONS.md) are execution evidence.

## What happens when two addresses refer to the same byte?

[`mdRun`](../scripts/kernel/access/MirrorBase.form) executes the RAM decoder
and dispatcher using **one physical store**. Each offer takes the current
public root and the physical pre-state. The low 4 MiB are identity mapped.
The high window starts at `0xffff800000000000` and aliases physical offset
zero. In the user interval [`maReal`](../scripts/kernel/access/MapBase.form)
uses the non-creating walk on the actual, unmasked table words. This is a
total address function for the execution model, not a hardware fault rule.
The separate guard reads only visible table words. It tests the full
virtual ranges **and** the translated ownership of every byte.

* For a permitted issue, the masked resolution is the real one. Physical
  targets are visible and below 3 GiB. Writes stay at or above `0x181000`.
  In the user interval the resident mapping evidence covers all 4096
  offsets and excludes the reserved low 4 MiB.
* [`mnIssue`](../scripts/kernel/access/MotionStep.form) relates the issued
  request to the actual successor RAM, including the fault cases. The
  [scatter](../scripts/kernel/access/MeshBase.form) commits in increasing
  virtual offset order using **pre-issue** translations. Unwritten bytes
  are unchanged. If targets alias, the last write wins. A readback law
  for every offset requires distinct destinations. Neither a TLB nor a
  second translation after a partial write is implicit here.
* [`MkLaw`](../scripts/kernel/access/MarchLaw.form) compares the decoded
  execution with the independent linked instruction and frame charges.
  For initially loaded code this includes each guarded prefix, and the
  execution with the guard removed up to its first refusal. The root and
  RAM need not remain fixed between instructions. At reset the actual
  loaded bytes give a successful first-spill witness, with [physical
  readbacks](../scripts/kernel/access/MastSeen.form) for page tables,
  all 33 gates, saved return address and spilled argument.

## Which interleavings are covered?

[`nsGo`](../scripts/kernel/access/NestRun.form) takes a finite list of owner
IDs, **not** instructions, charges, or outcomes. Each owner has a saved
configuration, a view of physical bytes and a public root selector,
interrupt and device interface. One dirty physical store passes from one
offer to the next. [Restore and save](../scripts/kernel/access/NestBase.form)
copy just the selected writable bytes. The initial store and all saved
files must contain bytes and agree with one loaded anchor below the
writable floor and above or at the physical ceiling. Those conditions are
preserved. This is an execution law for that switch algorithm on the
installed guest. It does **not** equate it with the tenant launcher's
bank implementation or prove that a real scheduler issues any given list.

1. [`ndPhysical`](../scripts/kernel/access/NodeLaw.form) checks every
   restored offer, including idle, interrupt and denial. It preserves the
   loaded image and equates the entire guarded execution with the linked
   price interpreter, for arbitrary terminal and event observations.
2. [Owner projection](../scripts/kernel/access/NoriaIsolation.form) compares
   the owner's observations with a solo run from its original file. Even
   the other files, dirty pool and schedule can vary if the selected
   file's public state agrees and its number of offers stays the same.
   The result compares public folds of the event histories, total charges
   for every tariff, and public peaks. It does not hide the schedule from
   an observer of elapsed time.
3. [`njLaw`](../scripts/kernel/access/NudgeLaw.form) checks all offers iff
   each file checks out in isolation for its offer count. Guarded and
   unguarded scans compute the same first refusal. They have identical
   histories, dirty stores and saves up to it. On refusal, the offending
   slot is identified on the common pre-state and the guarded response
   aborts. Extending the list cannot change that first index. No claim of
   successful execution after refusal follows.
4. [`ntProve`](../scripts/kernel/access/NauticWorld.form) constructs two
   **positive** reset budgets for any distinct two owners, allowing
   different initial registers, devices and worlds. Alternating while both
   have work and then draining the remainder realizes these counts. Every
   ordering with those counts and no other offers reaches both first
   spills in the unguarded execution. Each readback uses that owner's
   restored file, not whoever happened to run last. Both start at the
   launcher's actual load result. The reset port, low view and disabled
   interrupts are specific to this application.

The owner pays its solo event total plus two passes over its fixed byte
plan per offer, including idle. [`nnExact`](../scripts/kernel/access/NeedleAll.form)
also gives a lower bound for **one pass**: among schedules of single-byte
updates that copy every selected byte correctly on every legal dirty store
and have store-independent length, none uses fewer writes. A legal store
with every required byte different witnesses the bound. The theorem does
not price cycles, mailbox traffic, caches, copies by page remapping or
algorithms with variable write counts.

## What remains after a cached time slice?

[`zenOS`](../scripts/kernel/access/ZenWorld.form) also checks a controller
with **one restore and one save per time slice**, not per instruction.
Each token of a finite queue now supplies an owner and a tick budget.
[`zbGo`](../scripts/kernel/access/ZephyrBase.form) restores from that
owner's file into the current dirty pool, runs the guarded processor on
the installed guest, and passes the resulting pool and updated files to
the rest of the queue. It uses the cold-start cache that invalidates on
any proposed write or root change. Extra evictions are fixed per owner
and local clock. Neither the ledger nor a schedule of expected hits is
an input to the processor.

* **Complete replay.** [For every queue](../scripts/kernel/access/ZestProof.form),
  every fold over owners, budgets, histories, miss counts and final stores
  agrees with running the linked ledger and independently counting demand
  misses. The byte and loaded-anchor invariants survive every prefix.
* **Physical residue.** Choose any byte, even in overlapping views. The
  [last token selecting it for copy](../scripts/kernel/access/ZincBase.form)
  determines which **final saved file** contains its exact value in the
  pool. If none selected it, the original dirty byte remains. Each file
  retains its own original value outside its copy set. This is not a
  claim that a switch scrubs the pool.
* **Isolation and cost.** With the same per-owner policies and interfaces,
  a public observer of one owner's slices and restored endpoint gets the
  solo result. Other owners, their work and the initial dirty bytes may
  differ. The selected file must agree on visible state with a common
  solo start; the ordered list of its budgets must be the same. A total
  tick count alone need not give the same price. Each slice pays two
  copy passes (even for zero ticks), one unit per missed page key per
  tick, and a user-chosen event tariff. This is a logical bill, not
  elapsed time or protection against timing observations.
* **A positive launch.** On the reset interface above, the
  [first slice](../scripts/kernel/access/ZingProof.form) has a positive
  budget reaching the first spill. For any budget through that point,
  any schedule giving that owner such a first slice has the same public
  first-slice observations and miss count as running alone from the
  launcher's returned RAM. The reference history here is **unguarded**.
  Surrounding offers need not be successful.

These are laws of the stated dispatch and copy operations on the measured
processor model. They do not show that a physical PCID, hardware cache,
bank switch or scheduler implements those operations, or that any owner
will be selected.

## When does the physical translation proof stop?

[`orbitOS`](../scripts/kernel/access/OvenWorld.form) starts at the same
launcher handoff. It covers the first spill in a single boot and **both**
restored endpoints of the two-owner execution above. At each endpoint
it reads the active root from the machine world and uses the RAM after
the spill, not a separately supplied table image.

* [`opWalk`](../scripts/kernel/access/OpenBase.form) indexes the 512-way
  tables from the actual virtual address, including the high prefix. It
  reads little-endian eight-byte words in physical RAM. [`owLayout`](../scripts/kernel/access/OwlLayout.form)
  proves the result for every byte of the low 4 MiB identity mapping and
  the 3 GiB direct mapping at `0xffff800000000000`. Both return the exact
  displacement. There are four reads below 4 MiB and three for the 1,534
  large pages above it. Combining permissions along the path gives present,
  supervisor-only, writable exactly from physical `0x181000` on, executable
  only at low addresses in `[0x100000,0x17f000)`. These are walk depths,
  not cycle counts.
* [`oxReach`](../scripts/kernel/access/OvenReach.form) puts all linked
  text in that executable range: the exclusive end is `0x17efda`.
  [`OxText`](../scripts/kernel/access/OvenBase.form) gives the fetch
  result at every linked site through the walk, not just the initial PC.
  For each permitted operand byte we obtain the resident-user check or
  the matching physical kernel walk. In the latter case a write requires
  effective write permission and a non-executable destination.
* For any finite continuation choose a visibility policy, device,
  interrupt inputs and public root selector initially returning the
  installed root. [`ocTest`](../scripts/kernel/access/OceanBase.form)
  checks permission on the unguarded pre-state and compares the active
  root and [2,568 words](../scripts/kernel/access/OakBase.form) across
  the step: ten fixed pointers, 1,024 leaves and 1,534 large entries.
  Unrelated user slots are not part of that comparison.
* [`OaReport`](../scripts/kernel/access/OarBase.form) gives the first
  failing step or the horizon. Reaching the horizon is equivalent to
  permission on every earlier step **and** the installed root and table
  contents at every state through the endpoint. Through the common
  prefix we get guarded, unguarded and metered agreement, including the
  walked text at the last common state. Extending the horizon cannot move
  a failure already found.

There are two distinct failures. On denial the guarded step stops and the
abort persists. A permitted step can instead lose the installed layout:
the root changes or a compared word changes. In the latter case the proof
supplies a changed byte below 4 MiB, the last virtual destination offset
writing it, its physical address, authority and final value, even if other
offsets alias it. This is a diagnostic, **not** a runtime interlock that
prevents page-table writes. It proves neither perpetual preservation nor
arbitrary x86 fault behavior. The walk uses fresh loads and the specified
encoding; cached translations, hardware accessed/dirty updates and
invalidation are not covered by this result.

## Can a retained translation change an issue?

[`paradeOS`](../scripts/kernel/access/ParadeWorld.form) keeps the whole
paging report. From a state satisfying the installed entry result
`OiAt`, take its exact horizon `j`: the preceding issues pass permission
and preserve the root and checked kernel words. User tables can still
change. Choose any per-page, per-boundary replacement decisions.

* [`prRun`](../scripts/kernel/access/PrismBase.form) starts cold and
  runs the [cached CPU](../scripts/kernel/access/PixelBase.form) on its
  **own** history. Fetch and supervisor translations are uncached. A
  user data miss takes the pre-issue 4 KiB leaf; a hit does not refresh
  it. The cached path uses the selected rights and translations for
  reads and returned bytes, including aliases. It does not take the
  fresh execution, a hit schedule or a comparison result as input.
* [`pqSite`](../scripts/kernel/access/ParadeWorld.form) uses the same
  dock evidence and linked text as the rest of the application. At
  loaded visits to the two sites, with the specified device and no
  interrupt, Form derives the raw tick and the exact invalidation mask.
  INVLPG (ordinal 423) selects the page of RDI. MOV to CR3 (437)
  clears all lines even on a self-reload. Invalidation or replacement
  beats insertion at that boundary. This models non-global user pages
  without PCID; it does not emulate a processor's choice of extra flushes.
* [`pgInspect`](../scripts/kernel/access/PageantProof.form) proves a
  second cut `i ≤ j`. Inspecting the actual cached pre-states or
  inspecting the fresh trajectory with its reconstructed lines gives
  the **same first mismatch**, or `j` if none. The test compares
  required access and physical byte addresses, not every raw bit.
  For every prefix through `i` the entire histories agree, as do the
  cache observations and miss totals with their reconstructions.
  No equality of the two issues **at** a mismatch is asserted.
* A mismatch supplies a bad byte of an actual operand and a retained
  earlier fill with a different word. For every such raw change the
  [provenance proof](../scripts/kernel/access/PlumeProof.form) identifies
  a changed byte in the old walk's dependency envelope or terminal slot,
  its last changing tick between fill and reuse and the final store
  offset writing it at that tick. This works even when a parent update
  moves the leaf. The envelope is not a count of hardware reads.

Dropping every line suffices for equality through `j`. So does keeping
words equal at actual reuses, without requiring equality at unused
clocks. [`pnMeasure`](../scripts/kernel/access/PennyProof.form) counts
one miss per distinct cold demanded user page per tick. On fixed
reference demand and invalidation traces, never voluntarily dropping
minimizes this total, always dropping maximizes it, and even the maximum
is bounded by the sum of read and write widths. Cheapest need not mean
coherent. This is not elapsed time, a proof that every unrestricted
execution flushes correctly, or a result about hardware fault delivery,
accessed/dirty updates, speculative fills or remote shootdowns.

## When can the cached processor run without a comparison oracle?

[`questOS`](../scripts/kernel/access/QuestWorld.form) retains the mismatch
report above. It also checks two controllers that prevent stale reuse
in this model. Both start cold. Each chooses a word from **its own**
state before issuing, uses it for the data bus, and updates its lines
from the proposal and resulting tick. Neither execution takes the fresh
history, a coherence certificate or a precomputed flush schedule as input.

* The [selective controller](../scripts/kernel/access/QuietBase.form)
  tests every proposed destination byte at its **cached physical**
  address against the old walk for each key. The [test](../scripts/kernel/access/QuarkBase.form)
  covers all eight bytes of each dependency, including ancestors and
  the no-create terminal word. A collision invalidates that key, even if
  the proposed store is denied or restores the same bytes. A root change
  invalidates every key. The proof relates this mask to the fresh
  addresses and proves preservation of the walk for every retained line.
* The [blind controller](../scripts/kernel/access/QuailBase.form) instead
  evicts every key on any proposed nonempty write or a root change.
  Both controllers also honor the modeled control invalidations and any
  additional per-key replacement decisions. Eviction wins over filling.

[`qhAll`](../scripts/kernel/access/QuakeProof.form) compares these executions
with fresh `mdRun` for **every** horizon, initial state, common permit
function, device and interrupt inputs and voluntary replacement log.
The cached [data engine](../scripts/kernel/access/QuickBase.form) retains
that permit function. Even a denied or idle tick is part of the replay.
On the same demand sequence the miss bills satisfy

    selective without extra drops ≤ selective with drops
        ≤ blind with those drops ≤ total operand byte widths.

For the **installed** fetch, plan and public ports,
[`QyInstall`](../scripts/kernel/access/QueryProof.form) applies to the
guarded processor from a loaded state. Both histories equal execution
of the linked ledger at each prefix. The next tick equals the ledger
entry at the actual final state. The proof carries the protected image,
selected words and granted-byte permissions and translations there.
For two loaded, low-related starts and the same replacement choices,
[`qfAll`](../scripts/kernel/access/QuoitProof.form) also gives visible
history agreement and matching demands, validity, misses and costs for
the blind controller. The selective mask can depend on hidden physical
addresses; the proof does not make that claim for its cost.

At the installed paging continuation the [cut proof](../scripts/kernel/access/QuorumProof.form)
connects the engine using cached rights to that guarded ledger. For
`k < j` it transfers the next issue and access contract. At `j` it carries
the history and protected-code evidence, **not** permission for another
issue. This does not claim that the emitted x86 implements either snoop
policy. External writers, hardware fault delivery, page-walker side
effects and inter-CPU invalidation remain outside this model.

## Can a physical access be traced to a compiled check?

A successful call for 16 bytes does not cover an eight-byte read starting
at offset nine. Nor does a matching range suffice if a later mapping sends
the last byte elsewhere. [YieldOS](../scripts/kernel/access/YieldWorld.form)
adds a test of both facts to the **proof**, not to the running binary.
It gives a classification on the ordinary physical execution and a
separate guarantee for a stricter, screened execution. It does **not**
assume that the test always passes.

[At the installed continuation](../scripts/kernel/access/YaleBase.form),
use the same loaded state, root from the machine, device, interrupt rules,
visibility set and linked actions. The result applies at any loaded start,
in particular the paging handoff. For either coherent controller and any
additional evictions, [the history and next issue](../scripts/kernel/access/YonderProof.form)
agree with the processor using physical grants and with its linked ledger.
The words used for the current transfer come from that controller.

* [Search by call time](../scripts/kernel/access/YardBase.form) on this
  history. Check the decoded CALL target, entry on the next tick, saved
  continuation, entry and text conditions, allocator readiness and first
  exit with result one at the continuation. Check the mode and the **whole**
  requested span. The search returns the latest matching call or excludes
  every candidate satisfying this contract, not every possible way to
  justify a buffer.
* For each byte, [require a sample](../scripts/kernel/access/RhymeBase.form)
  during that call. The proposal must read eight bytes from the leaf slot,
  pass the physical gate, advance the PC and deliver the return-time word.
  [The actual loads](../scripts/kernel/access/YokePlaces.form) at ordinals
  7923 and 7964 (addresses `0x1086e0` and `0x10879a`) are checked against
  the guest code windows. The sampled
  root, slot and word must agree at return and at **every** tick from
  return through use. This does not demand uninterrupted stability between
  sample and return. The currently selected word gives the same physical
  destination at the requested offset.
* [Test both sides](../scripts/kernel/access/YokeBase.form) at their own
  widths. Any overlap with the user range requires a matching call, even
  when the base is outside that range. A zero-width side does not. At the
  first failed test before the chosen horizon, [the ordinary gate](../scripts/kernel/access/YawnBase.form)
  either denies the proposal or grants it despite a missing call witness.
  Up to the prestate at this boundary, the unmasked, ordinarily guarded
  and [screened histories](../scripts/kernel/access/YewBase.form) agree.
  At refusal the screen aborts and all its longer histories are fixed.
  This says nothing about the unmasked suffix.

[For a changed byte](../scripts/kernel/access/YardstickBase.form) in the
ordinarily guarded execution, identify the actual store, its last winning
offset among aliases, and the resulting value. Even after the screen
would stop, the byte is visible and there is either a complete record or
an explicit missing witness on a granted proposal. A complete record
uses the same winning offset in the cached and physical scatter. Its
address is a flat translation or is traced through the matching call's
return word. For a changed interval in the screened execution, or in the
unmasked execution up to the cut, the last change has such a record.

[Choose any set of physical bytes](../scripts/kernel/access/YuleBase.form).
Scan for the first **proposed** destination in the set among the admitted
steps, not just a change of value. Both controllers give the same boundary,
independently of evictions. Through the prestate there, every byte in the
set still equals its initial value on all five histories: unmasked,
physical, linked, cached and screened. If no proposal intersects it before
the cut, the screen preserves it through the whole requested horizon,
including any stopped suffix. An intersecting proposal may rewrite the
same value. Neither this test nor its proof assigns the set to a tenant.

## File metadata: source-level limits

The [resolver cut](../scripts/kernel/ResolveFlow.form) uses `ScopeDot`
for both dot components. `ScopeDotChecked` checks that mode 1 (mkdir)
continues and that mode 2 (unlink or rename) with a zero terminal byte
takes the refusal, given the indicated comparison rules and continuations.
[Architecture](../scripts/kernel/Architecture.form) binds this to the
`nsResolve` skip block. At the subsequent lookup cut, `ScopeLeafChecked`
requires both a terminal byte after separators and mkdir mode to finish
without inspecting the leaf. A parent must still be inspected. Neither
result proves all lookup errors, the subsequent `fsMeta` result or Linux
equivalence. [Native and guest tests](../scripts/kernel/test_mkdir_dot.py)
distinguish those questions.

The [fcntl range](../scripts/kernel/FdFlow.form) routes commands 5 through
38 remaining at that branch. [RecordPolicyChecked](../scripts/kernel/RecordPolicy.form)
requires a second guard admitting only 5 through 7 or 36 through 38. Its
source-level obligations include the validated request span before the
OFD PID read, the owner passed to the interval scan, conflict reporting
and the choice between process and final-description cleanup. On the
[flock cleanup path](../scripts/kernel/LocksFlow.form), `LockLastChecked`
requires a zero reference count before invoking record cleanup. These are
conditional results about the linked control-flow plans and their specified
reads, branches and callees. They do not prove global reference-count
correctness, interval-table invariants from arbitrary initial memory or
scheduler liveness. [Ownership tests](../scripts/kernel/test_ofd_locks.py)
exercise the close paths, including final disposal by a socket.

For the pidfd view, [PBRegistrationChecked](../scripts/kernel/ProcBootLaw.form)
requires registration of the descriptor directory on the common startup
path. The [open plan](../scripts/kernel/SelfOpenLaw.form) checks the
process descriptor kind before using its stored PID. It tests the result
of `pdState` and passes a tagged PID, not a pointer, to the snapshot path.
[CPNodeChecked](../scripts/kernel/ProcFileLaw.form) ties the two ordered
field calls to that tag. [PiFieldChecked](../scripts/kernel/ProcIdentityLaw.form)
checks the special minus sign and decimal one for the absent leader.
These conditional flow results rely on the stated directory, lookup,
process-state and rendering operations. They do not establish an invariant
for every possible task lifetime, PID reuse or arbitrary procfs input.
The [descriptor cut](../scripts/kernel/StatFlow.form) of `statCall`
selects mode 0444 on a regular file, zero size and zero `rdev` for a
node-less kind-22 snapshot with no device path. The character fallback
remains separate. This flow obligation fixes the branch and arguments to
`finish`. It does not establish general inode or mount identity. The
[lifecycle tests](../scripts/kernel/test_pidfdinfo.py) separately check
metadata before reading, fresh and short reads, reuse, notification and reap.

The [stamp commit](../scripts/kernel/StampAdvance.form) checks publication
of a shared nanosecond count and the node's mtime pair. A tie requires a
representable successor for strict advance. The previous count comes from
automatic updates, not the file. This does not prove monotonic file times
across arbitrary epochs, explicit timestamp changes or restarts.

The [sealed-prefix law](../scripts/kernel/SoftTools.form) checks refusal
under the registered-root, closed-archive and path-membership hypotheses.
It assumes canonical paths and the specified reads. It does not prove path
resolution. Reporting root ownership for selected archive entries is not
a general UID model. Neither source-level result follows from the compiled
buffer guard below.

## Which bytes and which observations?

[`vpRead`](../scripts/kernel/access/PureRead.form) uses RAM and a cursor.
For this build the fixed [extent](../scripts/kernel/access/PureExtent.form)
is 122,054 linked sites (520,142 modeled bytes) across [270 units](../scripts/kernel/access/ElfExtent.awk),
including an initial 477-site region (441 raw instructions
and padding). It reads prefixes of up to 12 bytes there, and 11 for the
ordinary [encoding grammar](../scripts/kernel/access/DecodeTree.form).
It reconstructs opcodes, operands, instruction boundaries and frame
charges, including [the two instructions before a frame subtraction](../scripts/kernel/access/PureFrame.form).
No per-site address, tag, instruction length, action or fee table is an
input to this decoder. The extent, starting address and grammars **are**
inputs to the result. The theorem does not characterize arbitrary malformed
x86, instruction fetch faults, speculative reads, or unmodeled branch targets.

The image inventory counts 1,214 regular procedures, 4,157 calls (including
the two entry callbacks), 518,411 translated bytes and 1,743 trusted entry
bytes. The 520,154-byte total includes 12 bytes before the modeled extent
at `0x10000c`. The model has 324 effect proofs covering 39,759 rows, 292
instruction proofs and 552 stack proofs.

The ordinary [Binder](../scripts/kernel/machine/BindMain.form) checked
**37,630 linked machine propositions** and 3,220 proof arguments across
Form frames. The 5,371 stack charges cover two handoffs, 1,214 entries
and 4,155 call sites in generated code. There are 319 joined proof sheets.
An independent count of the generated files found 317 physical sectors,
37,519 marked rows and 111 fixed entry and descriptor rows. The sheet and
sector limits remain 320 each. Nine additional [byte abbreviations](../scripts/kernel/machine/BoundRows.form)
shorten the generated source. The spelling theorem and the [packing
flow](../scripts/kernel/machine/BindPublishFlow.form) are checked separately.
Counting rows or predicting that the text fits does not admit the image.

The policies protect linked text and hidden bytes. The stock access test
uses the visible view, the selected root and [current RAM](../scripts/kernel/access/WalkTrace.form),
not a forever-valid grant cached at boot. The public interface to a raw
operation or interrupt and its allowed memory transfers are specified by
[the bus](../scripts/kernel/access/GlobalBus.form) and
[interrupt](../scripts/kernel/access/GlobalInterrupt.form) contracts.
These are not arbitrary functions that can inspect private RAM or write
any byte. The guarded results apply to each finite prefix, including failure
and retry. The [two-run result](../scripts/kernel/access/ScopePair.form)
requires loaded states related by the same view and public interrupt
decisions. It compares the first refusal, requests through that boundary,
public observations and modeled charges, not private bytes or wall time.

## What the compiled buffer guard proves

The [checked windows](../scripts/kernel/access/FleetBook.form) resolve
ordinals and byte addresses in the same emitted slab. Start at the
linked `userOk` with a word-sized argument and frame register file,
a correctly placed writable stack with room for the nested frames,
the caller's return IP in RAM and the [ordinary entry permissions](../scripts/kernel/access/EntryUnit.form).
The [machine theorem](../scripts/kernel/access/InstalledBytes.form) is about
this call with interrupts off. It needs no hypothesis that the guard
passes, returns, or chose the right branch.

* Modes other than 0 and 1 return zero. For either allowed mode, a
  zero length returns one, even for a non-user pointer.
* For a nonempty request, the compiled `pgBytes` calls
  [`pgLimit`](../scripts/kernel/access/InstalledLimit.form). All 37 sites
  of that function are bound, including both epilogues. Its result is
  the nonwrapping exclusive end if the span fits in [4 MiB, 2⁴⁷), and
  zero otherwise. The same value is obtained in the source flow for
  arbitrary continuations. Any positive-width subaccess from or above
  the base ending at or below that result lies inside the span. For
  instance an eight-byte use at offset nine does **not** fit a 16-byte
  grant. This theorem concerns the full width, not just its first byte.
* The [actual spill and reload](../scripts/kernel/access/ByteFinal.form)
  of that result determine the next branch. Zero returns failure through
  both frames. A nonzero result reaches the page-mask code with the
  exact end, original arguments and saved frames intact. The completed
  paths restore the outer frame and stack pointers.

* The [installed sweep](../scripts/kernel/access/InstalledTrail.form) continues
  through the mask setup, per-page loop, possible refill and both return
  paths. The proof is by [induction](../scripts/kernel/access/TrailRun.form)
  on the remaining distance, not a check of a fixed number of pages.
  Each page that passes advances the cursor by 4096. The ordinary and
  post-refill branches use their **own** eight-byte reads. In particular,
  a successful page-in is not itself permission to skip a reload.

For a valid nonempty span the precise statement is a continuation rule,
[`TrPaid`](../scripts/kernel/access/TrailBase.form). To use it, supply the
[residual operations](../scripts/kernel/access/RampPort.form) and handle
both the zero return and the one return. The operations receive evidence
of reaching the actual call or read. Continuing a call needs a machine
run back from that entry, the register and caller-frame guarantees and a
word-sized result; continuing a read needs permission for the full word
and a bound on the value. Neither successful lookup nor successful refill
is stipulated. On the success branch, every byte of every positive-length
contained subspan has a corresponding page witness: a reached lookup,
its returned slot, a sampled word in reached RAM and the required mode
bits. The evidence is relative to the **same guard entry**, not necessarily
the same RAM snapshot across pages. It is not a permanent grant.

[The six-window theorem](../scripts/kernel/access/InstalledFlight.form)
discharges the lookup and both indirect reads. With creation disabled, the
[compiled walk](../scripts/kernel/access/FlightWalk.form) returns the exact
source result from the RAM at **that call**, including the absent and
restricted cases. The shifts are 39, 30, 21 and 12. The proof covers the
compiled frame, [raw CR3 read and return](../scripts/kernel/access/FlightPorts.form),
index calculation and descent, not the unreachable allocation branch.
The result is small or a computed direct-map slot. Reaching the latter
justifies the load under [full-word permissions](../scripts/kernel/access/FlightTable.form)
for those addresses. Byte-valued initial RAM stays byte-valued at every
finite horizon; without that input, raw cells need not even fit a byte.

For the [stronger continuation rule](../scripts/kernel/access/FlightProof.form),
use a word-sized CR3, byte-valued RAM and enough stack for the inner call.
The checked interpreter needs the entry and slot permissions and the two
specified device operations. The permission-erased version instantiates
those operations directly. This intermediate step leaves the refill call.

[The installed refill proof](../scripts/kernel/access/InstalledDraw.form)
then handles the policy decision, both masks, `pgPermitted`, `pgEntry`,
`pgFill` and the raw invalidation. The CALL at site 6233 (`0x106987`)
adds [`0x64190`](../scripts/kernel/access/DeckFillSites.form) to the
return PC `0x10698c` to reach site 102405 (`0x16ab1c`), the first
instruction of `pgTakeUser`. The [landing](../scripts/kernel/access/Ticket102125Tail.form)
starts proof page 102405 immediately after the [return at site 102404](../scripts/kernel/access/BrookTakeCut.form).
This [seam](../scripts/kernel/access/PathSeam.form) lies inside one unit and one hardware page.
The [seven helper receipts](../scripts/kernel/access/Windows.awk)
cover units 0, 402, 5254, 5688, 6154 and [102125](../scripts/kernel/access/Ticket102125.form).
The last unit has separate receipts for the RAM helpers and the
`pgTakeUser` tail.
The checked policy needs slot write permission and the specified invalidation
and return operations. In this current-RAM model there is no translation
cache; the stub is charged, not a claim about physical TLB behavior.

[The refill result](../scripts/kernel/access/DraftResult.form) separates
policy denial, empty allocation and successful publication. Denial returns
zero without invoking the allocator. A nonzero allocation leads to the
[actual PTE store, invalidation and readback](../scripts/kernel/access/DraftPublish.form),
not an assumption that the target page became accessible. The caller
reloads and checks the word.

[The allocator proof](../scripts/kernel/access/InstalledBay.form) follows
`pgTakeUser` through `pgRamCheck`, `pgRamLink` and `pgRamPage`. It
uses the four real metadata reads and, on reuse, the next link read from
the head. Invalid high-pool checks, a self-link or a rejected next link
return zero. Reuse updates the head and free count. Fresh allocation
advances the cursor. The disabled case and empty, exhausted high pool
reach [the low allocator](../scripts/kernel/access/InstalledSpring.form):
`pgTake`, `kAlloc` and the zeroing path through `kZero`. Insufficient room
there is also an ordinary zero result. The
[ordered source interpretation](../scripts/kernel/access/BargeMatch.form)
uses the actual quoted continuations. A nonzero result has a reached
state on the same execution where [all 4096 bytes are zero](../scripts/kernel/access/BargeResult.form),
including reuse and fallback. That point is not a promise about later RAM.

[The resulting guard theorem](../scripts/kernel/access/InstalledWave.form)
has no allocator callback. It needs the stack interval between the writable
lower bound and the arena at `0x1cb000`, including 488 bytes for the
[deepest layout](../scripts/kernel/access/DrawBase.form). The checked
version needs the relevant word, page and raw-operation permissions;
the permission-erased version supplies them directly. The high-pool
[address proof](../scripts/kernel/access/BightProof.form) needs no
assumption that a page selected by a successful check fits. The exceptional
outcome is an [actual authorized allocation](../scripts/kernel/access/WaveBase.form)
where fallback is needed and the low result fails its address test. This
does not prove that the low allocator always satisfies it, that a page
is fresh, aligned and exclusively owned, or that every access by a syscall
is covered by a successful check.

## What happens at a reached guard entry?

[The installed history theorem](../scripts/kernel/access/InstalledHoist.form)
starts from the modeled loader, not a supplied permission trace. Initial
RAM can be any byte map, or the low bytes of an arbitrary word map.
[Byte certificates](../scripts/kernel/access/InstalledHull.form) cover the
headers, boot code, each checked text unit, read-only data, initialized
writable data and padding. They establish the byte bound for the *loaded*
RAM, not just the input to the loader.

Use the permission-erased machine, interrupts off, with reset, CR3,
invalidation and byte fill [implemented](../scripts/kernel/access/InstalledWave.form)
and the remaining device and interrupt handlers supplied through the bus
interface. For every tick count at which the machine is in the linked
`userOk` entry configuration (including a continuation), the
[call theorem](../scripts/kernel/access/HoistCalls.form) gives the following
alternatives. It does not assume that a particular caller arrives there.

1. Some linked text byte differs. The [first change](../scripts/kernel/access/HawkFirst.form)
   to that byte has an exact tick, pre-state, covering destination and
   width. At that pre-state the stock policy for **every** root would
   refuse the request. This may be later than the first refusal overall.
   The changed-text case is excluded for entries up to and including
   the pre-state of the first refusal.
2. Text agrees but the [entry check](../scripts/kernel/access/HoistInputs.form)
   fails. No choice of frame base can meet the required stack bounds,
   word widths and saved return address together. The test recovers the
   sole candidate from the live stack pointer and reads the saved IP from RAM.
3. Text and the entry check agree. The [guard outcome](../scripts/kernel/access/HavenBase.form)
   is a zero or one return or a reached malformed allocation as above.
   A successful nonempty request includes the reached no-create walk,
   slot and mode-checked sample for each covered byte. Each such observation
   and each reported endpoint is on the **same execution from boot**.

On every reported interval from entry, [all intermediate prefixes](../scripts/kernel/access/HarborRuntime.form)
retain loaded text and leave the modeled RAM cells in [4 MiB, 2⁴⁷)
unchanged. Every positive operand lies entirely in the low writable
range or in the high band; high operands are eight-byte reads or writes
or 4096-byte writes. This follows by proving agreement with a more restrictive
[auxiliary check](../scripts/kernel/access/HarborBase.form), not by adding
a runtime guard. With the stock policy instead, any first refusal on
such an interval either crosses the high mapping ceiling or writes
below its writable offset. RAM cell separation in this machine does not
prove that real virtual aliases are disjoint or that no check ever fails.

## From a direct call to a later access

[The installed caller theorem](../scripts/kernel/access/InstalledJet.form)
specializes the entry proof to all **339 direct calls** to `userOk`. The
[call catalogue](../scripts/kernel/access/Jade.awk) contains the setup and
result spill at each call, 337 four-instruction comparisons, 199 distinct
landing records and eight other instructions. The latter include delayed
consumers and a forwarded result. Each item is proved from the emitted
instruction and operands of a measured unit. Relative branches use the
*next* byte address. A [positive byte interval](../scripts/kernel/access/JadeRise.form)
proves the ordinal at a landing, even across a page boundary. The counts
are an inventory of the linked image, not an execution count.

The generated coordinates share their high bits in ordinary Form definitions.
Three hexadecimal digits supply the low twelve bits. This keeps the combined
application within the checker limit without omitting any site. A regression
moves the shared high bits and requires the page proof to fail at the first
4 KiB crossing in the measured userText unit.

At any boot prefix at the first argument load, there is either an earlier
text change or [four executed instructions](../scripts/kernel/access/JetProof.form)
lead to the guard. They load the precise three arguments, including the
actual choices of immediate versus memory, and push the correct return IP.
The entry test can now use the **pre-call** operands and registers. Text
is checked for change again after the push: stack separation is not assumed.
For a valid entry with a Boolean return:

* The [return tick](../scripts/kernel/access/JettyFirst.form) is uniquely
  determined as the first exit from the guard regions. A stopped execution
  is used to prove this, not to modify the live interpreter. The
  [prefix and suffix](../scripts/kernel/access/QuarryGap.form) relate
  samples, the return and any later horizon on the unrestricted history.
* The following [spill](../scripts/kernel/access/JetCase.form) writes the
  Boolean to the caller's frame. The theorem relates the physical slot
  to the caller's original frame pointer. For any later read of a different
  value, the address changed or a specific byte of this slot was overwritten,
  with the earliest writing operation identified. With intact code, an
  immediately following matching comparison executes its four steps with
  the recorded condition and destination. The stronger consumer theorem
  below also covers all the delayed and forwarding cases.
* After **nonempty success**, at every horizon from the return on, choose
  any contained, positive-width access in the requested direction and any
  public root selector. The [current verdict](../scripts/kernel/access/QuartzSpec.form)
  agrees for the actual permission function and the full byte sweep.
  Either every byte is granted with translation evidence, or there is a
  **least** failing byte. Refusal distinguishes a different root, a changed
  [walk or slot word](../scripts/kernel/access/QuartzBase.form), and a
  still-inadmissible mapping. A changed word identifies a byte and its
  first covering write since the relevant guard observation. In particular,
  a valid high allocation need not lie in the stock policy's physical band.
  A past success does **not** justify ignoring the current verdict.

These are statements about every reached site in this model. They do not
prove that every boot reaches a call, that all argument frames are valid,
that every caller uses the correct result on every path, or that every
later operand is in a requested span. The source and model inventory checks
are part of the build; they are not a proof that an arbitrary source program
was compiled correctly.

## The issued operation after a check

The [consumer theorem](../scripts/kernel/access/InstalledJetway.form)
uses the linked raw CR3-write and return sites and a device model that
implements them. It uses the actual spill from the same first exit, not a
second witness that the caller eventually received the same Boolean.
Besides an earlier text change, the measured paths are:

* 335 adjacent comparisons. Each executes the reload, literal, comparison
  and branch with the recorded polarity and ordinal destination.
* `fsMeta` saves another word first. The two eight-byte slots are proved
  disjoint even for a wrapping slot address. `ptySet` jumps into a shared
  comparison. `pollBuffer` returns the value; the return model includes
  termination, successful resumption and a saved-IP mismatch fault.
* `cloneCall` calls `kSwitch` first. The two caller instructions, two raw
  steps and comparison operate on the updated state. Rather than assuming
  a fresh stack, [the proof](../scripts/kernel/access/JetwayBase.form) shows
  either a comparison with the original Boolean or a changed word, overlap
  with the intervening push and an identified write to a changed byte.

For a nonempty success, [the continuation](../scripts/kernel/access/KiteBase.form)
keeps the original base, extent and mode. At **every** later tick on the
unrestricted run it examines the descriptor selected by the RAM-fetch
interpreter, including separate source and destination widths. An empty
side needs no bytes. A positive-width side entirely outside the user
interval still has the stock check. For one touching the interval, even
from below, [the additional test](../scripts/kernel/access/KnotBase.form)
requires the **entire** side to fit and the direction to be allowed. A
write approval can serve a read, not vice versa. A grant also requires
current translation evidence. A refusal identifies a failing operand:
outside the extent, wrong direction, current denial despite a suitable
extent and direction, or a stock denial for a non-user transfer.

For example, for any base the [extent law](../scripts/kernel/access/KeelSafety.form)
accepts an eight-byte read at offset 8 in a 16-byte allowance. At offset
9 it rejects the read; index 7 of the read is the first byte outside. No
claim about current mapping follows from the extent law alone.

[For each horizon](../scripts/kernel/access/KeepRun.form), a comparison
run starting at the return applies this check **and** the stock policy.
Its prefixes agree with the original run through the first failing issue's
pre-state, and that issue aborts in the comparison run. This is a
check against **one** approval, not a claim that the program must use it
for all future operations. A later transfer may have a different approval.
The additional check is not a runtime interposer in the guest.

## Which earlier check authorized this operand?

[The installed history law](../scripts/kernel/access/InstalledKeep.form)
considers **all** earlier entries to the guard on the same unrestricted
boot, not only a selected call or a supplied list. Its conclusions hold
for every horizon, whether or not the next request passes. It uses the
single-CPU device and interrupt assumptions of the guard proof above.

* [Entry and completion](../scripts/kernel/access/KivaBase.form) check the
  active PC, return stack, ABI, nonempty range and original text. They
  check the allocator precondition at actual take sites before the first
  exit, not a guessed success bit. The proof identifies the first exit,
  a return value of one and the guard's real positive page evidence.
* [The lookup](../scripts/kernel/access/KeysBase.form) chooses the greatest
  matching entry tick strictly before use. The return must have occurred by
  use. The saved mode and half-open extent must authorize the **whole**
  operand. The source and destination can have different witnesses. If
  no match exists, every proposed entry, return and use time satisfying
  those tests is excluded. This is not a test of lexical scope, tenant
  identity or intent; a matching permission is not consumed by a use.
* [The pin check](../scripts/kernel/access/KiltBase.form) concerns every
  byte in that operand. It relates actual positive pre- or post-fill
  PTE reads to the root, slot and word at return. All three must still
  agree at **every** tick from return through use. The proof relates the
  frame and every within-page offset. Even without a pin, the
  [page result](../scripts/kernel/access/KeenBase.form) locates the first
  observed disagreement, including one later undone. A root change is
  distinguished from a changed walk or leaf with an identified RAM write.
* [At each issue](../scripts/kernel/access/KeywayBase.form) the stock
  policy still applies. A positive side intersecting user space needs
  the additional witness above. [A clocked replay](../scripts/kernel/access/KeystoneBase.form)
  has the same charged histories as both unrestricted and stock execution
  through the first refusal's pre-state. On refusal the checked execution
  stops, preserving the machine state. Later horizons keep that first index.
* [On any unrestricted segment](../scripts/kernel/access/KestrelBase.form),
  if a user RAM byte differs between endpoints, the proof identifies
  its first changing tick and the real write operand. Either that side
  has a complete write authorization including that byte, or that issue
  would be refused. [Without a write authorization](../scripts/kernel/access/KestrelLock.form)
  for the byte, its value in the clocked replay equals its boot value.
  A change on the unrestricted run then forces a refusal before the horizon.

The distinction matters: this is **not** a proof that the unrestricted
machine always passes the checks. Nor does the modeled RAM address alone
establish a physical x86 alias or DMA isolation result.

## How the conclusion is checked

1. From the repository root run `bash scripts/kernel/build.sh form-kernel`.
   The host measures the ELF and work record, makes the linked quotation,
   runs [the mandatory access gate](../scripts/kernel/access/check.sh) on
   those products and rechecks their identities before publication.
2. Each unit supplies checked arguments for the same ordered code tree.
   [The grammar generator](../scripts/kernel/access/Grammar.awk) builds
   proof terms over its actual instructions. Cross-unit control and byte
   windows and the final application use the same stream. The separately
   checked window, grammar and caller proofs supply exactly that tree, not
   a second program with the same dimensions. Large roots are
   [sliced by declaration dependency](../scripts/kernel/access/Cut.awk),
   retaining definitions, proof bodies and whole inductive families. This
   avoids paying for unrelated declarations in the bounded checker; it does
   not replace dependencies with postulates.
3. The native Form checker emits term frames. [Frame resolution](../scripts/kernel/access/Frame.awk)
   and [application binding](../scripts/kernel/access/Bind.awk) check shared
   declaration identity including bodies and family order, then match every
   actual argument against the exact checked domain. Missing, reordered,
   incompatible or merely convertible arguments are not accepted as exact
   matches. The final applications are `installedImage`, `installedTables` and
   `zenOS`. The last applies `zcLaw`, `ziLaw` and `zeLaw` to the same
   two trees and their `yieldOS` proof. That proof applies `yjBoth`, `ymLaw`, `ynLaw`, `ypLaw`,
   `yuLaw` and `yvWeave` with `admittedPort`, `admittedWindows` and
   `questOS`. That combines `qvCert`, `qyBuild` and `qcCut` with
   `paradeOS` on the **same** launcher and guest. The latter takes
   `pgInspect`, `pqFlush` and the same
   `admittedDock` evidence as `installedOS`. It retains `orbitOS`, which
   applies the physical walk and continuation proofs to `nexusOS`.
   That application takes `nxDispatch` and the checked `mappedOS`
   result built from `joinedOS`. Each application uses the
   same `admittedPort` proof applied to all guest slabs. The last one
   takes the result of `installedOS` at that
   very port, as well as `admittedHost` at every launcher slab. The
   consumer proofs of reset, RAM access and guard lifetime are applied
   with all arguments supplied. The two inventories have separate
   ordinals and share identical declarations where they overlap.
   This is **not** one monolithic checker invocation. The
   checker and the adapters for extracting and quoting input, reading frames
   and composing checked applications remain in the trust boundary.
4. [Image controls](../scripts/kernel/test_access.py) exercise the production
   path. [Frame controls](../scripts/kernel/test_access_frames.py) exercise
   the binder in isolation. [Compiled controls](../scripts/kernel/test_access_compiled.py)
   recheck a clean dependency closure and a changed implementation. Checker
   exhaustion alone is not evidence of a false proposition.
   The positive image test also retains the real output before cleanup and
   independently asks Form to check the applications. At each proof call it
   quantifies over the exports with their exact types. It checks the emitted
   actions against the expected binders, arguments and result and expands
   each earlier proof call back into the original term. All three terms
   and goals must match. Swapping a slab or passing the wrong receipt must
   fail native type checking. As a separate check it follows the actual slab
   arguments in these goals, pairs each image page with its checked text
   equality and reads back the literal bytes. These must reproduce the
   launcher's executable segment and every file-backed byte of the four
   guest loads, including headers and initialized data. Single-byte edits
   to each of the six sources must be caught. Form also checks the two
   entry points, segment offsets, physical bases, file widths, code size
   and zero-fill boundaries against binary naturals built from the ELF
   fields. The imported declarations must match the admitted frames. A
   one-unit change to any measurement must fail type checking. This is a
   check of the adapter, not a proof of ELF parsing or of a real loader. It does not
   remove the adapter from the build's trust boundary.

The gate does not prove that a physical loader implements `geStart`, that
all reachable unrestricted executions avoid a refusal, that hardware raw
operations, page walks, aliases, interrupts and DMA refine these models, or
that the entire scheduler, allocator and syscall interface preserve tenant
ownership. See the [remaining whole-system obligations](COMPLETION.md#m2-bootable-kernel).
