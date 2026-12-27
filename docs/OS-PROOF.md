# What the installed supervisor proof checks

The ordinary [host build](../scripts/kernel/build.sh) checks the **same**
linked supervisor in three ways before publishing it: the installed program,
its initialization of page tables, and the machine that fetches from RAM.
The joint conclusion is [`WholeOS s`](../scripts/kernel/access/InstalledOS.form).
Here `s` is a particular ordered collection of checked code and operands,
not a quantifier over possible operating systems. The results are about
Form's single-vCPU machine, **not** arbitrary behavior of an x86 processor,
KVM, a Linux application or a device.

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

## Which bytes and which observations?

[`vpRead`](../scripts/kernel/access/PureRead.form) uses RAM and a cursor.
For this build the fixed [extent](../scripts/kernel/access/PureExtent.form)
is 115,533 sites, including an initial 477-site region (441 raw instructions
and padding). It reads prefixes of up to 12 bytes there, and 11 for the
ordinary [encoding grammar](../scripts/kernel/access/DecodeTree.form).
It reconstructs opcodes, operands, instruction boundaries and frame
charges, including [the two instructions before a frame subtraction](../scripts/kernel/access/PureFrame.form).
No per-site address, tag, instruction length, action or fee table is an
input to this decoder. The extent, starting address and grammars **are**
inputs to the result. The theorem does not characterize arbitrary malformed
x86, instruction fetch faults, speculative reads, or unmodeled branch targets.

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

The [checked windows](../scripts/kernel/access/ByteBook.form) resolve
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

Reaching the page-mask code does not by itself establish a successful
page walk or page-in. The [source decision and loan proofs](MACHINE-PROOFS.md#supervisor-user-buffer-access)
are not a simulation of every path from every syscall to each use.

## How the conclusion is checked

1. From the repository root run `bash scripts/kernel/build.sh form-kernel`.
   The host measures the ELF and work record, makes the linked quotation,
   runs [the mandatory access gate](../scripts/kernel/access/check.sh) on
   those products and rechecks their identities before publication.
2. Each unit supplies checked arguments for the same ordered code tree.
   [The grammar generator](../scripts/kernel/access/Grammar.awk) builds
   proof terms over its actual instructions. Cross-unit control and byte
   windows and the final application use the same stream. The separately
   checked window and grammar proofs supply exactly that code tree, not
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
   `installedOS`. This is **not** one monolithic checker invocation. The
   checker and the adapters for extracting and quoting input, reading frames
   and composing checked applications remain in the trust boundary.
4. [Image controls](../scripts/kernel/test_access.py) exercise the production
   path. [Frame controls](../scripts/kernel/test_access_frames.py) exercise
   the binder in isolation. [Compiled controls](../scripts/kernel/test_access_compiled.py)
   recheck a clean dependency closure and a changed implementation. Checker
   exhaustion alone is not evidence of a false proposition.

The gate does not prove that a physical loader implements `geStart`, that
all reachable unrestricted executions avoid a refusal, that hardware raw
operations, page walks, aliases, interrupts and DMA refine these models, or
that the entire scheduler, allocator and syscall interface preserve tenant
ownership. See the [remaining whole-system obligations](COMPLETION.md#m2-bootable-kernel).
