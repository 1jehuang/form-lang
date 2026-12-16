import FormLang.Stage2.NamedVectorCompile
import FormLang.Stage2.NamedControlNative
import FormLang.Stage2.NativeDelivery
import FormLang.Simd.VectorPlanFrame

/-!
# Reserved scalar compilation and native vector stage handoff

The scalar ISA snapshot and the reloaded ELF payload are taken from the
same final modeled physical RAM. The table supplied to the separate SIMD
stage model is the scalar backend's absolute `Reloc.layout` table. This is
not a proof of the host copying the table from the guest or of the named
assembler or SIMD patcher machine code executing.
-/
namespace FormLang.Stage2.NamedVector
open Isa Backend.Rv64 NativeBootstrap NativePhysical
open Simd.Relocation (Row reserve ScalarPayload compact patched)
open Simd.Relocation.VectorPlan (frame nativeTable runWords)

variable {p : Program} {xs : NamedParse.Bytes}

/-- The actual booted scalar compiler on the emitted Sys A suffix. The
Form stream is selected by its cursor and the native stream by ELF reload. -/
def Snapshot (p : Program) (isa raw : List Nat) : Prop :=
  ∃ data img v n b, Artifact.codes data = p.text ∧ CompilerRun img data v n ∧
    RamHalt (elf img).data.toList (initialTarget p.text) (NativePhysical.snapshot (Artifact.framed data))
      5554 v b n ∧
    let mem := ramCells b
    isa = isaSnapshot mem ∧ payloadWords (output mem) = some raw ∧
    FaithfulTranslation (reserve p.image) (output mem) ∧ Commit mem p.text.length (output mem)

/-- No premise on the output size, the use of a virtual temporary or
success of scalar relocation. The scalar backend has a real layout even
if there are no named scalar registers. -/
theorem Admitted.snapshot (h : Admitted xs p) :
    ∃ isa raw, Snapshot p isa raw ∧ isa = assemble (reserve p.image) ∧ ScalarPayload p.image raw := by
  obtain ⟨ins, compiled, _, size⟩ := h.scalar.2.1.native_bound
  have normal := ordinary (admission (C := reserve p.image) (k := 0) (rest := reserve p.image) compiled).1
  have payload : ScalarPayload p.image (ins.map RInstr.encode) := by
    refine ⟨normal, ?_⟩
    rw [Reloc.words_eq, Backend.Rv64.lower, lowerProgram, ite_eq_right (by simp [normal]), compiled]; rfl
  obtain ⟨data, file, codes, span⟩ := NamedScalar.framed (code := reserve p.image) h.output
  have eq : Artifact.codes data = p.text := codes
  have parsed : Front.parse (Artifact.codes data) = some (.asm (reserve p.image)) := by
    rw [eq]; exact h.scalar.1
  have fit : Validated.WordsFit (Artifact.codes data) := by rw [eq]; exact h.scalar.2.2
  obtain ⟨img, v, n, b, boot, halted, _, recorded, commit⟩ := compile_snapshot span parsed fit compiled size
  rw [eq] at halted
  have len : p.text.length = data.length := by rw [← eq, Artifact.codes, List.length_map]
  refine ⟨_, _, ⟨data, img, v, n, b, eq, boot, halted, ?_⟩, recorded.snapshot, payload⟩
  dsimp only
  rw [commit.valid.2.2.2, len]
  exact ⟨rfl, reload compiled size, faithful_image compiled size, commit⟩

/-- The plan, Sys-produced ISA, Sys-produced payload and the ordinary
prefix table are sufficient for *both* stages of SIMD relocation. -/
theorem Admitted.native (h : Admitted xs p) :
    ∃ isa raw rows, Snapshot p isa raw ∧ isa = assemble (reserve p.image) ∧
      ScalarPayload p.image raw ∧ compact p.image = some rows ∧
      runWords (frame p.records isa raw (nativeTable p.image)) = some (rows, patched p.image raw) := by
  obtain ⟨isa, raw, snap, rfl, payload⟩ := h.snapshot
  obtain ⟨rows, ok⟩ := compact_success h.lowered
  refine ⟨_, _, _, snap, rfl, payload, ok, ?_⟩
  rw [← p.cells_eq, Simd.Relocation.VectorPlan.runWords_exact h.checked.valid
    (scalar_operands h.scalar.2.1) h.capacity payload, ok]; rfl

end FormLang.Stage2.NamedVector
