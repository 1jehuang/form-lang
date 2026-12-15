import FormLang.Architecture.BootInputWitness
import FormLang.Backend.X64StagedRun
import FormLang.Architecture.ServicePlatformTemplateChunks
import FormLang.Architecture.ServicePlatformTemplateSlot

/-! The actual two slot replacements on the embedded template produce the
accepted staged image. The enormous common spans stay symbolic. -/
namespace FormLang.Architecture.ServicePlatformTemplate
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedImage Backend.X64ShippedPaired
open Backend.X64StagedPolicy ServicePlatformTemplateChunks ServicePlatformTemplateSlot
/-- The same two one-byte records written by the paired development witness. -/
def prepare (file : ByteArray) := stage (stage file .a 41 1) .b 0 2

theorem prepared : prepare shipped = staged := by
  obtain ⟨lp,la,lm,lb⟩ := spans
  have first : shipped.data.toList = p ++ a ++ (m ++ b ++ q) := by
    simp only [source,List.append_assoc]
  have h := write .a 41 1 first lp la
  have second : (stage shipped .a 41 1).data.toList =
      p ++ (record 41 1).data.toList ++ m ++ b ++ q := by
    simp only [h,List.append_assoc]
  have pos : (p ++ (record 41 1).data.toList ++ m).length = Placement.fileBase .b := by
    rw [List.length_append,List.length_append,lp,lm,bytes,List.length_append,List.length_replicate]
    rfl
  apply ByteArray.ext
  apply Array.ext'
  rw [prepare,write .b 0 2 second pos lb,bytes,bytes,target]

/-- Reconstruct the independently validated service requests using the
certified tree, not a whole-file reduction or a digest comparison. -/
theorem validate : BootInputWitness.validate (prepare shipped) = true := by
  rw [prepared,BootInputWitness.validate,staged_certificate staged_paired staged_receipt,staged_shim]
  simp only [ServiceCertificate.job,ServiceCertificate.word,Sys.KBootPages.entry,stagedView.le]
  decide +kernel

theorem admission : ServiceCapstone.check (prepare shipped) = some Backend.X64StagedRun.wire := by
  rw [prepared]
  exact Backend.X64StagedRun.admission

#print axioms prepared
#print axioms validate
#print axioms admission
end FormLang.Architecture.ServicePlatformTemplate
