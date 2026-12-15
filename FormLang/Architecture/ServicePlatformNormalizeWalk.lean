import FormLang.Architecture.ServicePlatformIntStub

namespace FormLang.Architecture.ServicePlatformNormalizeWalk
open BootByteWalk ServicePlatformStepRead

variable {initial ram m : Bytes}

/-- A nonempty low window preserved by the push reads the linked bytes and
leaves the same page marks as a single read. -/
private theorem window (t : Sys.KBootPages.Tenant) (v : ServicePlatformAccess.Valid m)
    (pc n : Nat) (span : pc + (n+1) ≤ 0x103000)
    (same : ∀ a, pc ≤ a → a < pc + (n+1) → m a = ram a) :
    gather t pc m (n+1) = some (ServiceLoader.block ram pc (n+1), ServiceSupervisor.postRam m t) := by
  have eq : ServiceLoader.block m pc (n+1) = ServiceLoader.block ram pc (n+1) := by
    apply congrArg List.ofFn
    funext j
    exact same _ (by omega) (by omega)
  rw [(windowExact v t pc (n+1) (.inl span)).1, ServicePlatformStepMarks.repeated, eq]

theorem yield_at (t : Sys.KBootPages.Tenant) (h : ServicePlatform.Handoff initial ram)
    (v : ServicePlatformAccess.Valid m)
    (same : ∀ a, 0x100229 ≤ a → a < 0x100232 → m a = ram a) :
    gather t 0x100229 m 9 = some ([0x6a,0,0x68,0x80,0,0,0,0xeb,7], ServiceSupervisor.postRam m t) := by
  rw [← ServicePlatformIntStub.linked h]
  exact window t v 0x100229 8 (by decide) same

theorem exit_at (t : Sys.KBootPages.Tenant) (h : ServicePlatform.Handoff initial ram)
    (v : ServicePlatformAccess.Valid m)
    (same : ∀ a, 0x100232 ≤ a → a < 0x10023a → m a = ram a) :
    gather t 0x100232 m 8 = some ([0x6a,0,0x68,0x81,0,0,0,0xfc], ServiceSupervisor.postRam m t) := by
  rw [← ServicePlatformIntStub.exit_linked h]
  exact window t v 0x100232 7 (by decide) same

#print axioms yield_at
#print axioms exit_at
end FormLang.Architecture.ServicePlatformNormalizeWalk
