import FormLang.Architecture.ServicePlatformUserSeed
import FormLang.Architecture.ServicePlatformFirstSetup
import FormLang.Architecture.ServicePlatformUserTables

namespace FormLang.Architecture.ServicePlatformUserLive
open BootByteWalk ServicePlatformUserSeed
open Sys.KBootPages (Tenant)

theorem live {ram m : Bytes} (a : ServicePlatformFirstWalk.Live ram m)
    (tab : ServicePlatformUserTables.Tables (backing ram m)) :
    ServicePlatformFirstWalk.Live ram (backing ram m) := by
  refine ⟨tab.valid, a.code.transfer ?_, ?_⟩
  · intro p lo
    exact unchanged ram m p (by omega) (by omega) (by omega)
  · intro p key
    exact (unchanged ram m p (by omega) (by omega) (by omega)).trans (a.kept p key)

theorem slot (ram m : Bytes) (t : Tenant) (i : Bool) :
    let p := 8 * Sys.KBootQuota.saved i
    ServicePlatformFirstEffect.finalRam t (backing ram m) p = m p := by
  have lo : 8 * Sys.KBootQuota.saved i < 0x101010 := by cases i <;> decide
  have off : ServicePlatformStepMemory.Outside (8 * Sys.KBootQuota.saved i) := by
    intro root l _
    cases root <;> simp only [Sys.KBootPages.root] <;> omega
  exact (ServicePlatformFirstEffect.frame t (backing ram m) _ off (by omega) (by omega)).trans
    (unchanged ram m _ (by omega) (by omega) (by omega))

#print axioms live
#print axioms slot

end FormLang.Architecture.ServicePlatformUserLive
