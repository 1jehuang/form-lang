# M2 trap lowering: executable byte envelope, not full M2.4

## Requirement and result

The original M2.4 objective remains boot, trap and context code written in Sys
and compiled. This change does **not** satisfy that objective. It closes a
specific missing connection: supported trap instruction bytes now execute against
`Sys.X86Trap` semantics, with a proved interrupt-envelope refinement and an
actual `boot.S` object-byte regression.

Owned additions:

* `FormLang/Backend/X64Trap.lean`: canonical byte encoder, independent opcode-table
  decoder, fuel-bounded executable byte semantics, and IRQ-envelope refinement.
* `scripts/X64Trap.lean`: emit the byte witnesses, assemble the actual boot source,
  compare save/restore subsequences, and kill two source mutants.
* This document records the exact integration seam and remaining requirement.

## Supported instructions and trust boundary

| Form | Canonical bytes | Semantic target |
| --- | --- | --- |
| `swapgs` | `0f 01 f8` | `X86Trap.step .swapgs` |
| `push r64`, excluding RSP | `50+r`, or `41 50+(r-8)` | `X86Trap.step (.push r)` |
| `pop r64`, excluding RSP | `58+r`, or `41 58+(r-8)` | `X86Trap.step (.pop r)` |
| `iretq` | `48 cf` | `X86Trap.term .iretq` |
| `sysretq` | `48 0f 07` | `X86Trap.term .sysretq` |

Specification reference is Intel SDM, order 325462, revision 084, Volume 2
instruction entries PUSH, POP, SWAPGS, IRET/IRETD/IRETQ and SYSRET. The existing
Sys model additionally cites Volume 3A section 6.14 for interrupt frames.
The opcode table and existing Sys instruction semantics remain a trusted reading
of that specification. GNU assembler agreement is differential evidence, not a
proof that Intel hardware implements this model.

Only the listed canonical encodings are accepted. Unknown encodings, PUSH/POP RSP,
truncation, and trailing bytes after the requested instruction count fail with
`none`. The `Reg` type prevents unsupported RSP operands from being constructed.
The byte runner permits arbitrary instruction lists, including a terminal in the
middle. It is not a non-returning-procedure type checker. The IRQ template uses a
single final IRETQ, matching the existing `NR` structure.

## Proved connection

* `decode_encode`: each canonical instruction decodes back to itself, preserving
  every arbitrary suffix. Case proofs cover every supported register.
* `bytes_execute`: induction on arbitrary instruction lists proves execution of
  the emitted bytes equals execution of their semantic operations. No test-sized
  bound is imposed on instruction lists.
* `run_save` and `run_restore`: connect the register blocks to the existing Sys
  pushes/pops with the exact x86 register numbering.
* `irq_bytes_refine`: execute encoded SWAPGS, encoded saves, the explicit external
  body transformer, encoded restores, then encoded SWAPGS/IRETQ. This equals the
  existing typed `irqStub` execution for every state and body transformer.
* `irq_bytes_roundtrip`: inherit `irq_roundtrip` for every total body satisfying
  `KBody`, from CPL 3 with canonical RIP and sufficient abstract kernel-stack
  space. Saved GPRs, user RSP/RIP/RFLAGS/selectors and both GS bases are restored.

There are no new axioms, `sorry`, or native-decide proofs. The body is **not**
assigned pretend machine bytes. Its external transformer and `KBody`/`Total`
obligations are visible at the API seam. SYSRET has an executable encoding and
uses the existing partial terminal semantics, but this change does not encode the
GS-relative accesses in `sysStub` or claim a compiled syscall round trip.

## Actual boot regression

Run from the repository root, with a scratch output directory outside the checkout:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Backend.X64Trap FormLang.Architecture.BootDispatch FormLang.Sys.KCarve FormLang.Backend.X64
python3 scripts/check-proof.py FormLang/Backend/X64Trap.lean scripts/X64Trap.lean
lake env lean --run scripts/X64Trap.lean "$JCODE_SCRATCH_DIR/m2-trap-lowering"
```

The script emits the boot save order, reverse restore order, IRETQ, and the three
privileged opcode witnesses. It assembles the unmodified real
`scripts/formboot/boot.S` with `CASE=0`, extracts `.text` from the relocatable
object, and uses `nm` symbol offsets to bound the comparisons:

1. The generated 15-GPR save bytes must occur exactly once between `interrupt`
   and `synchronous`.
2. The generated reverse restore bytes followed by the existing boot metadata
   skip (`add $16, %rsp`, `48 83 c4 10`) and generated IRETQ must occur exactly
   once in the text at or after `resume`.
3. Compile the real dispatch and carve objects with the existing production Lean
   emitters, link with the real `kernel.ld`, then repeat both byte-subsequence
   checks on the linked kernel's `.text` using relocated symbol offsets.
4. Independently assemble SWAPGS/IRETQ/SYSRETQ and compare their complete `.text`
   to the generated privileged witness.
5. Reassemble two modified copies of the real boot source. Swapping RAX/RBX in
   the save order and replacing IRETQ with RET must each fail the byte comparison.

Observed: object and linked-kernel comparisons passed and both source mutants
were rejected. These are exact instruction-subsequence checks before and after
linking, not equality of the whole stub and not a QEMU boot execution test. The
metadata skip bytes are a regression witness only and have no new semantic
proof here. `objdump -h` supplies only the linked `.text` address for indexing,
not disassembly or semantic evidence.

## Remaining integration seam

`X64Trap` is an importable backend module, built explicitly, not yet called by
Stage2 Sys code generation or the production boot image path. The production
boot source still contains handwritten assembly. Its actual save/pop blocks and
IRETQ agree with these generated bytes, but that agreement is not a proof of the
whole handler:

* Boot does not use the GS-swapping IRQ template. Its state, private stack and
  current-job accesses need an appropriate Sys procedure and simulation relation.
* Boot's user CS/SS are `0x23`/`0x1b`. The Sys model's syscall selector constants
  are `0x33`/`0x2b`, so the syscall model is not silently identified with boot.
  The generic interrupt round-trip theorem restores the incoming selectors.
* Sys memory and RSP are abstract **8-byte slot indices**, and GPR values are
  unbounded naturals. This is not a byte-addressed machine-state refinement.
* CR3 switching, TSS updates, segment clearing, CLD, frame metadata, vector/error
  normalization, stack validation, trap dispatch and the external body call are
  not encoded by this module.
* The existing IRET model checks CPL and canonical RIP only. Descriptor validity,
  all architectural IRET faults, page permissions, stack wraparound, asynchronous
  nested events and full RFLAGS behavior are not supplied by this change.

To finish M2.4, compile those Sys boot/trap/context procedures through the normal
backend, discharge the external body and concrete-state simulation obligations,
replace the handwritten production slices, and exercise the resulting linked
boot image. This supported envelope reduces that gap without redefining the
original acceptance requirement.
