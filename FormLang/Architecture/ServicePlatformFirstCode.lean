import FormLang.Architecture.ServicePlatformStepMemory
import FormLang.Architecture.ServicePlatformInitWindows

namespace FormLang.Architecture.ServicePlatformFirstCode
open BootByteWalk ServicePlatformSnapshot

structure Text (m : Bytes) : Prop where
  gate : ServiceLoader.block m 0x10011b 10 = PairedImage.firstJob.data.toList
  resume : ServiceLoader.block m 0x100337 37 = PairedImage.resumeSetup.data.toList
  restore : ServiceLoader.block m 0x10035c 39 = PairedImage.restoreBytes.data.toList

theorem Text.transfer {m n : Bytes} (h : Text m) (same : ∀ a, a < 0x100400 → n a = m a) :
    Text n := by
  have block (a k : Nat) (bound : a+k ≤ 0x100400) :
      ServiceLoader.block n a k = ServiceLoader.block m a k := by
    apply congrArg List.ofFn
    funext j
    exact same (a+j.val) (by omega)
  exact ⟨(block _ _ (by decide)).trans h.gate, (block _ _ (by decide)).trans h.resume,
    (block _ _ (by decide)).trans h.restore⟩

theorem live {initial ram m z} (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) z)
    (ok : ServicePlatformStepMemory.Agrees m z) : Text m := by
  apply Text.transfer (m := ServicePlatformInitBytes.byte z)
  · have cert := (admitted h ram).1
    obtain ⟨_, _, _, gate, resume⟩ := PairedImage.task_sites cert
    refine ⟨?_, ?_, ?_⟩
    · exact (ServicePlatformInitWindows.window h f ram (a := 0x111b) (n := 10) (by decide)).trans
        (congrArg (fun b : ByteArray => b.data.toList) gate)
    · exact (ServicePlatformInitWindows.window h f ram (a := 0x1337) (n := 37) (by decide)).trans
        (congrArg (fun b : ByteArray => b.data.toList) resume)
    · exact (ServicePlatformInitWindows.window h f ram (a := 0x135c) (n := 39) (by decide)).trans
        (congrArg (fun b : ByteArray => b.data.toList) (PairedImage.restore_site cert))
  · intro a ha
    apply ok.outside
    intro t l _
    cases t <;> simp only [Sys.KBootPages.root] <;> omega

end FormLang.Architecture.ServicePlatformFirstCode
