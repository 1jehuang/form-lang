import FormLang.Architecture.ServicePlatformYield

namespace FormLang.Architecture.ServicePlatformVoluntaryPreserve
open Backend.X64
open BootByteWalk (word)
open BootInterrupt (frame)
open BootPair (token)
open ServicePlatformInitBytes (byte)

/-- Byte agreement preserves the complete saved frame and both dispatcher writes. -/
theorem words {o e w i u} (d : ServicePlatformYieldDispatch.Dispatched o e w i)
    (same : byte u = byte w) :
    (∀ j, j < 22 → word (byte u) (frame i + 8*j) = w.m.mem (frame i + 8*j)) ∧
    word (byte u) (token i) = token i ∧
    word (byte u) 0x101130 = token (!i) := by
  rw [same]
  refine ⟨?_, (d.aligned _ (by cases i <;> decide)).trans d.image.slot,
    (d.aligned _ (by decide)).trans d.image.result⟩
  intro j _
  have al : frame i % 8 = 0 := by cases i <;> decide
  exact d.aligned _ (by omega)

theorem held {u w : XSt} (same : byte u = byte w)
    (h : ∀ j, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (byte w)) j 1 false) :
    ∀ j, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (byte u)) j 1 false := by
  rw [same]
  exact h

end FormLang.Architecture.ServicePlatformVoluntaryPreserve
