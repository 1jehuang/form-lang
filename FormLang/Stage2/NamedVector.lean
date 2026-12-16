import FormLang.Stage2.NamedVectorStatus
import FormLang.Stage2.NamedVectorNative
import FormLang.Simd.VectorPlan

/-!
# Named vector assembly, mixed control flow and the SIMD handoff

`translate_iff` gives the exact two outputs from byte spelling and source
guards. `early_failure`, `late_failure` and `total_zero` classify errors.
`handoff_compile` recovers the typed row stream from the exported records
and decimal Sys text. `file_sound` connects successful vector files to the
reserved scalar compiler's physical RAM output and to the packed SIMD
stage model, including both output images. No branch-reach, scalar lowering
or consumer-acceptance premise is required.

Scope: bytes supplied to `bootstrap/registers.form` after any preprocessing,
without the NUL. This verifies the algorithms, not execution of that guest's
trie, buffers or instructions, or of `bootstrap/simd.form`. The proved
compiler run begins at the generated Sys text. The SIMD frame uses the
backend's canonical absolute relocation table, not a proof of the host
copying it from RAM. No claim about executing the patched application.
-/
namespace FormLang.Stage2.NamedVector
open Isa
open NamedParse (Bytes)
open Simd.Relocation (Row reserve)
open Simd.Relocation.VectorPlan (Emission admitBytes)

variable {xs text : Bytes} {ws : List Nat} {p : Program}

/-- Only the published data cross this boundary. There is no parallel
stream of tags specifying how many fences make up a vector record. -/
def handoff (packet : List Nat × Bytes) : Option (List Row) :=
  match Front.parse packet.2 with
  | some (.asm code) => Simd.Relocation.VectorPlan.admit packet.1 (assemble code)
  | _ => none

theorem Admitted.handoff (h : Admitted xs p) : handoff (p.records, p.text) = some p.image := by
  unfold NamedVector.handoff
  dsimp only
  rw [h.scalar.1]; exact admit h.lowered

theorem handoff_compile (xs : Bytes) : (translate xs).bind handoff = compile xs := by
  cases eq : compile xs with
  | none => rw [translate, eq]; rfl
  | some image =>
    obtain ⟨p, h, rfl⟩ := compile_iff.mp eq
    rw [h.published, Option.bind_some, h.handoff]

/-- The two streams also round-trip via the host u64-cell representation. -/
theorem Admitted.packed (h : Admitted xs p) :
    admitBytes (p.records.flatMap (Backend.Rv64.le · 8))
      ((assemble (reserve p.image)).flatMap (Backend.Rv64.le · 8)) = some p.image := by
  have fields := scalar_operands h.scalar.2.1
  rw [← p.cells_eq]
  exact Simd.Relocation.VectorPlan.admitBytes_iff.mpr
    ⟨h.checked.valid, fields, Simd.Relocation.VectorPlan.pack_cells h.checked.valid,
      Simd.Relocation.VectorPlan.pack_isa fields, h.capacity⟩

/-- The very same native payload recovered from the RAM snapshot is used
in the packed frame. `Emission` includes the compact u64 image, patched
u32 payload, status counts, byte lengths and final ECALL. -/
theorem Admitted.emission (h : Admitted xs p) :
    ∃ raw rows input image body, Snapshot p (assemble (reserve p.image)) raw ∧
      Emission p.image raw rows input image body := by
  obtain ⟨isa, raw, snap, rfl, payload⟩ := h.snapshot
  have reach := (Simd.Relocation.VectorPlan.payload_iff (admit h.lowered) h.checked.edges).mp
    ⟨raw, payload⟩
  obtain ⟨words, rows, input, image, body, emit⟩ := Simd.Relocation.VectorPlan.emit h.checked.valid
    (scalar_operands h.scalar.2.1) h.capacity h.checked.edges reach
  have same : words = raw := Except.ok.inj (emit.scalar.emitted.symm.trans payload.emitted)
  subst words
  exact ⟨_, _, _, _, _, snap, emit⟩

/-- Successful byte input satisfies the real host framing checks. Output
lengths, the split, Sys frontend admission, native scalar execution and
both vector stage outputs refer to a single parsed program. -/
theorem file_sound {data : Artifact.Bytes} (ok : translate (Artifact.codes data) = some (ws, text)) :
    Artifact.input data = some (Artifact.framed data) ∧
    Artifact.cells (Artifact.framed data) = some (Artifact.codes data ++ [0]) ∧
    status (Artifact.codes data) = (ws.length, (ws ++ text).length) ∧
    ∃ p, Admitted (Artifact.codes data) p ∧ ws = p.records ∧ text = p.text ∧
      Front.parse text = some (.asm (reserve p.image)) ∧ handoff (ws, text) = some p.image ∧
      ∃ raw rows input image body, Snapshot p (assemble (reserve p.image)) raw ∧
        Emission p.image raw rows input image body := by
  obtain ⟨p, h, rfl, rfl⟩ := translate_iff.mp ok
  refine ⟨?_, Artifact.cells_framed _, h.status, p, h, rfl, rfl, h.scalar.1, h.handoff, h.emission⟩
  obtain ⟨pos, span, bytes⟩ := h.parsed.1
  rw [Artifact.codes, List.length_map] at pos span
  apply ite_eq_left
  refine ⟨pos, span, ?_⟩
  intro mem
  exact Nat.lt_irrefl 0 (bytes _ (List.mem_map_of_mem (f := UInt8.toNat) mem)).1

/-! ## RV64 guest controls

These are the two complete prefix/text pairs and two count pairs read
from the deployed `registers-seed` guest. The forward jump lands at the
terminal label after the eight slots, not one compact instruction later.
-/
namespace Cases

private def bytes (s : String) := s.toList.map Char.toNat
private def fences (count : Nat) := (List.replicate count (bytes "\n5 0 0 0")).flatten

theorem vector_only : translate (bytes "registers\nvectors a\na=a+a") =
    some ([16,1,0,0, 22,0,0,0], bytes "A 12" ++ fences 12) := by decide +kernel

theorem crossing_load : translate (bytes "registers x\nvectors a\ngoto e\na=[x]\ne:") =
    some ([16,1,0,0, 20,0,0,0], bytes "A 20" ++ fences 11 ++ bytes "\n7 0 9 0" ++ fences 8) := by
  decide +kernel

theorem split_shift : status (bytes "registers x\nvectors a\na=a< <a") = (0, 0) := by decide +kernel

theorem undefined_label : status (bytes "registers x\nvectors a\na=1\ngoto absent") = (8, 0) := by
  decide +kernel

end Cases
end FormLang.Stage2.NamedVector
