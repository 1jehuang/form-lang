import FormLang.Machine.VectorBoot
import FormLang.Machine.ExpandedRows
import FormLang.Machine.PackedWire

/-! The compact rows and patched file of a verified vector receipt are
accepted by the independent byte reader. In particular the source plan,
not just a program with the same behavior, is recovered. -/
namespace FormLang.Machine.VectorGenerated
open Stage2 Backend.Rv64 Simd Simd.Relocation Stage2.ProofVector Stage2.NativeBootstrap
open Stage2.Artifact (Bytes)

variable {files : ProofGate.Files} {tr : ProofGate.Transcript} {file input image body : Bytes}
  {q : ProofSource.Plan} {p : NamedVector.Program} {m : Nat → Nat} {rows : List (List Nat)}

/-- No success flag for the overlay, assembler or ELF consumer is required.
    The checked payload and receipt uniqueness suffice to identify the file. -/
theorem origin (h : Verified files tr file q p m rows input image body) :
    ∃ xs, lowerA (reserve p.image) = .ok xs ∧ xs.length * 4 ≤ 0xec000 ∧
    raw m = xs.map RInstr.encode ∧ file = candidate xs (patched p.image (raw m)) := by
  obtain ⟨xs,lower,_,size⟩ := h.source.admitted.scalar.2.1.native_bound
  have em := h.emission.scalar
  have words := em.emitted
  rw [Reloc.words_eq,Backend.Rv64.lower,lowerProgram,
    ite_eq_right (by simp [em.normal]),lower] at words
  have same : raw m = xs.map RInstr.encode := (Except.ok.inj words).symm
  refine ⟨xs,lower,size,same,Eq.symm (h.result.unique tr _ ?_)⟩
  have comp := NamedVector.compile_iff.mpr ⟨p,h.source.admitted,rfl⟩
  simp only [verify,ProofGate.plan_iff.mpr h.source.source,Option.any_some,h.source.named,
    beq_self_eq_true,Bool.true_and,comp,lower,Except.toOption,h.emission.compacted,←same,
    ProofGate.check_iff.mpr h.passed]


/-- Reversing compact jumps does not invent a new plan, even when some
    rows occupy many scalar slots or an edge targets the terminal ECALL. -/
theorem recovered {rs words} (pr : VectorMixed.Program rs rows words)
    (fields : ∀ i ∈ reserve rs, VectorPlan.operands i = true)
    (bound : (Isa.assemble (reserve rs)).length ≤ 65536)
    (isa : HostPacking.pack 8 rows.flatten = some image) :
    VectorCheck.recover ⟨image.toArray⟩ = some rs := by
  obtain ⟨g,hit,eq⟩ := ExpandedRows.restore pr
  have len : rows.flatten.length / 4 = rs.length := by
    rw [(compact_size pr.compacted).2, Nat.mul_div_cancel_left _ (by decide)]
  simp only [VectorCheck.recover,(PackedWire.read isa).1,
    Option.bind_eq_bind, Option.bind_some,len,hit,eq]
  exact VectorPlan.admit_iff.mpr ⟨pr.typed,fields,rfl,rfl,bound⟩

/-- Every library emission with a valid reservation program and room for
    reset is accepted. No receipt or successful independent check assumed. -/
theorem emitted {rs words} (typed : VectorPlan.Valid rs)
    (fields : ∀ i ∈ reserve rs, VectorPlan.operands i = true)
    (bound : (Isa.assemble (reserve rs)).length ≤ 65536)
    (emit : VectorPlan.Emission rs words rows input image body)
    (same : VectorCheck.image rs words = file) (fit : NativeTrapRun.Fits file) :
    VectorCheck.recover ⟨image.toArray⟩ = some rs ∧
    VectorCheck.check ⟨image.toArray⟩ ⟨file.toArray⟩ = true := by
  have h := recovered ⟨typed,emit.compacted,emit.scalar⟩ fields bound emit.isa
  refine ⟨h,?_⟩
  have payload : HostPacking.pack32 (patched rs words) = some (file.drop 0x5000) := by
    have b := emit.payload
    rw [HostPacking.pack32_exact,Artifact.packElf_exact] at b
    rw [←same,VectorCheck.image,VectorFile.payload,← b.2]
    exact emit.payload
  unfold NativeTrapRun.Fits at fit
  rw [List.length_drop] at fit
  simp [VectorCheck.check,ByteArray.size,fit,h,emit.compacted,emit.scalar.emitted,
    emit.scalar.normal,emit.isa,payload,same]


/-- A successful vector compiler receipt fixes the exact program and
    provides the layout and room facts needed by the reset theorem. -/
theorem receipt (h : Verified files tr file q p m rows input image body) :
    VectorCheck.recover ⟨image.toArray⟩ = some p.image ∧
    VectorCheck.check ⟨image.toArray⟩ ⟨file.toArray⟩ = true := by
  obtain ⟨xs,_,size,words,eq⟩ := origin h
  have len : (patched p.image (raw m)).length = xs.length := by
    rw [h.emission.scalar.size.2,words,List.length_map]
  obtain ⟨same,fit⟩ := VectorFile.written size len
  have src := h.source.admitted
  rw [eq]
  exact emitted src.checked.valid (NamedVector.scalar_operands src.scalar.2.1) src.capacity
    h.emission same.symm fit

end FormLang.Machine.VectorGenerated
