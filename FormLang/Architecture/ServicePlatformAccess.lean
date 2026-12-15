import FormLang.Architecture.ServiceSupervisor

namespace FormLang.Architecture.ServicePlatformAccess
open BootByteWalk

/-- Any byte walk preserves every aligned table word modulo A/D bits. -/
theorem same (m : Bytes) (v l f : Nat) (w u x : Bool) (g i : Nat) (hi : i < 512) :
    X86.Ni.Same (word (walkBytes v l (f*4096) w u x m).2.2 (g*4096 + 8*i))
      (word m (g*4096 + 8*i)) := by
  rw [← (walk_corresponds v l f w u x m _ (view m)).post g i hi, ← view m g i hi]
  exact BootCacheLive.walkL_same v l (f*4096) w u x _ (g*4096+i)

/-- The three supervisor accesses are all above the low code region. -/
theorem text (m : Bytes) (t : Sys.KBootPages.Tenant) (v : Nat) (lo : v < 0x103000) :
    ServiceSupervisor.postRam m t v = m v := by
  unfold ServiceSupervisor.postRam
  let b := Sys.KBootPages.root t * 4096
  change access (access (access m b) (b + 4096)) (b + 8192) v = m v
  have bound : 0x103000 ≤ b := by unfold b; cases t <;> decide
  simp only [access, mark, ite_eq_right (show v ≠ b + 8192 by omega),
    ite_eq_right (show v ≠ b + 4096 by omega), ite_eq_right (show v ≠ b by omega)]

end FormLang.Architecture.ServicePlatformAccess
