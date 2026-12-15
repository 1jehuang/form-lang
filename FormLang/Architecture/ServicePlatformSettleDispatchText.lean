import FormLang.Architecture.ServicePlatformSettlePair

namespace FormLang.Architecture.ServicePlatformSettleDispatchText
open Backend.X64 BootByteWalk
open ServicePlatformSettleReload (args)
open ServicePlatformSettleOuter (result)

variable {lsr : Nat → Nat} {m : Bytes} {irq : XSt} {t : BootSerialReturn.S}
  {j : Nat} {i : Bool} {y z u v : XSt} {n : Sys.KAdmission.Mem} {f g : Nat}

/-- The entire executable interval survives reset, settlement and argument reload. -/
theorem text (tr : ServicePlatformSettleStart.Trace lsr m irq t j i y)
    (p : ServicePlatformSettlePair.Pair m (ServicePlatformInitABI.back y) t i z u v n f g) :
    ServicePlatformYieldText.Text (ServicePlatformInitBytes.byte (args (result i v))) := by
  intro a lo hi
  refine (ServicePlatformInitBytes.readback m _ a ?_).trans (tr.ready.text a lo hi)
  have below : a - a % 8 < 0x100db4 := by omega
  have keep := (Scrub.Low.Access.call tr.reset.call tr.reset.path).2.1
  refine (p.frame _ (by omega) (.inl (Nat.lt_trans below (by cases i <;> decide)))).trans ?_
  refine (keep _ ?_).trans ((tr.reset.ready.rest _ (.inl (Nat.lt_trans below (by cases i <;> decide)))).trans
    (congrFun tr.reset.mem _))
  intro used
  exact Nat.not_le.mpr (Nat.lt_trans below (by cases i <;> decide)) (Scrub.Low.Access.isolated used).2.1

#print axioms text
end FormLang.Architecture.ServicePlatformSettleDispatchText
