import FormLang.Architecture.ServicePlatformInstallOverlay
import FormLang.Architecture.ServicePlatformIntRead

namespace FormLang.Architecture.ServicePlatformInstallLookup
open BootByteWalk ServicePlatformInstallMemory ServicePlatformInstallTask
open ServicePlatformIntDescriptor ServicePlatformIntRead

/-- Both user gates are selectable directly after installation, before the next CALL. -/
theorem live {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    let m := installed (patch ram)
    idtr m = PairedImage.idtr ∧ select m 128 = some 0x100229 ∧ select m 129 = some 0x100232 := by
  let m := installed (patch ram)
  have reg (a : Nat) (lo : 0x1010ae ≤ a) (hi : a < 0x1010b8) : m a = ram a :=
    (low _ a (by omega)).trans (ServicePlatformInstallTask.off ram a (by omega))
  have gates (a : Nat) (lo : 0x102800 ≤ a) (hi : a < 0x102820) : m a = overlay ram ram a := by
    have eq := congrFun (ServicePlatformInstallOverlay.exact ram) a
    rw [ServicePlatformFirstWrites.off _ _ _ a (by omega),
        ServicePlatformFirstWrites.off _ _ _ a (by omega)] at eq
    exact eq.trans (local_eq _ _ _ _ (ServicePlatformInstallTask.off ram a (by omega)))
  have first := lookup h reg fun a lo hi => gates a lo (by omega)
  have second := exit_lookup h reg fun a lo hi => gates a (by omega) hi
  exact ⟨first.1, first.2.2, second.2.2⟩

#print axioms live
end FormLang.Architecture.ServicePlatformInstallLookup
