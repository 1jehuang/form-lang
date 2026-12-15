import FormLang.Architecture.ServicePlatformBlocks
import FormLang.Backend.X64QuotaLow

namespace FormLang.Architecture.ServicePlatformQuotaExtent
open Backend.X64 Backend.X64.Dispatch.Low Backend.X64.Quota.Low

/-- The linked accounting encoding has exactly the decoded instruction span. -/
private theorem encoding {b i op body bs} (d : Quota.Low.Decoded b i op body)
    (enc : Sys.KAdmission.admissionBytes (Sys.KBootQuota.idOf i) false op = .ok bs) :
    let P := text body
    bs.size = bpos P P.length ∧ encFrom P 0 P = .ok bs.data.toList ∧ ∀ x ∈ P, XOk x := by
  change (do let body ← lowerA (code i op) (epi ++ [XInstr.ret]); encodeAll (text body)) = .ok bs at enc
  rw [d.1] at enc
  change encodeAll (text body) = .ok bs at enc
  obtain ⟨bytes, eb, rfl⟩ := encodeAll_ok enc
  refine ⟨?_, ?_, ?_⟩
  · simpa [ByteArray.size, bpos] using (encFrom_spec _ _ _ _ eb).1
  · simpa using eb
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · simp [headCode,Backend.X64.saved] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [XOk,GP]
    · refine lowerFrom_xok (code i op) _ ?_ _ 0 _ d.1 x hx
      intro y hy; simp [epi,Backend.X64.saved] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [XOk]

/-- The exact linked instruction bytes and operand validity for quota text. -/
theorem encoded {b i op body} (ok : PairedImage.accept b) (d : Quota.Low.Decoded b i op body) :
    let P := Quota.Low.text body
    let off := Sys.KBootQuota.offset i op
    let bs := (b.extract off (off + bpos P P.length)).data.toList
    encFrom P 0 P = .ok bs ∧ ∀ ins ∈ P, XOk ins := by
  obtain ⟨bs, enc, _, slice⟩ := (Sys.KBootQuota.linked ok).2 i op
  obtain ⟨size, result⟩ := encoding d enc
  dsimp only
  rw [← size, slice]
  exact result

/-- Both lanes' accounting procedures lie entirely in the first two code regions. -/
theorem extent {b i op body} (ok : PairedImage.accept b) (d : Quota.Low.Decoded b i op body) :
    let a := Sys.KBootQuota.offset i op
    let n := bpos (Quota.Low.text body) (Quota.Low.text body).length
    (0x1000 ≤ a ∧ a+n ≤ 0x1db4) ∨ (0x18000 ≤ a ∧ a+n ≤ 0x18c39) := by
  obtain ⟨bs, enc, _, _⟩ := (Sys.KBootQuota.linked ok).2 i op
  have bound := ServicePlatformBlocks.segment (.account i op)
    ((PairedProcedures.exact_bytes _).trans enc)
  have addr : PairedProcedures.offset (.account i op) = Sys.KBootQuota.offset i op := by
    cases i <;> cases op <;> rfl
  have low : Sys.KBootQuota.offset i op < 0x19000 := by
    cases i <;> cases op <;> decide
  rw [addr, (encoding d enc).1] at bound
  exact bound.imp_right fun h => h.resolve_right fun high => Nat.not_le_of_lt low high.1

end FormLang.Architecture.ServicePlatformQuotaExtent
