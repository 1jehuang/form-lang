import FormLang.Architecture.ServicePlatformInitBytes
import FormLang.Architecture.ServicePlatformLaunch

namespace FormLang.Architecture.ServicePlatformInitSlots
open Backend.X64ShippedAccept ServicePlatformSnapshot

/-- The two saved reservations witness why low-memory preservation excludes them. -/
theorem changed {initial ram b r z k} (h : ServicePlatform.Handoff initial ram)
    (run : ServicePlatformLaunch.Run ram b r z k) (i : Bool) :
    let a := 8 * Sys.KBootQuota.saved i
    ram a = 0 ∧ ServicePlatformInitBytes.byte z a = 2 := by
  constructor
  · cases i
    · refine (loaded h 0x2000 (by decide)).trans ?_
      rw [stagedView.get]; decide +kernel
    · refine (loaded h 0x2008 (by decide)).trans ?_
      rw [stagedView.get]; decide +kernel
  · rw [ServicePlatformInitBytes.byte, Nat.mul_mod_right, Nat.sub_zero, (run.charged i).1]
    rfl

end FormLang.Architecture.ServicePlatformInitSlots
