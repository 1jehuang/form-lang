import FormLang.Architecture.ServicePlatformPaidSafety

namespace FormLang.Architecture.ServicePlatformBootTraffic
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open ServicePlatform (reserved)
open ServicePlatformDma (Batch requests run_append)

/-- Replay sequential device traffic from any matching exterior. The prefix
runs after loading and before setup. Only exterior bytes and replies are compared. -/
theorem exterior {initial ram m : Bytes} {pre : Batch} {old s last f n g l i u rs lsr}
    (preRun : ServiceDma.run pre (ServiceLoader.load staged initial) = (ram,old))
    (safe : ServicePlatformPaidSafety.Safe ram lsr s last 733 f n g l i u rs)
    (outside : ServiceDma.AgreeOutside reserved initial m) :
    let d := ServiceDma.run (pre ++ requests last s) m
    ServiceDma.AgreeOutside reserved (ServicePlatformInitBytes.byte u.x) d.1 ∧ old ++ rs = d.2 := by
  have loaded : ServiceDma.AgreeOutside reserved (ServiceLoader.load staged initial) m := by
    intro a ha
    rw [← outside a ha, ServiceLoader.byte staged_receipt]
    unfold reserved at ha
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨same, answer⟩ := ServiceDma.run_agree (pre ++ requests last s) loaded
  rw [run_append pre _ (ServiceLoader.load staged initial), preRun] at same answer
  exact ⟨fun a ha => (safe.retained.exterior a ha).trans (same a ha), by rw [safe.replies]; exact answer⟩

#print axioms exterior
end FormLang.Architecture.ServicePlatformBootTraffic
