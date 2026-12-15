import FormLang.Architecture.BootRestore

namespace FormLang.Architecture.ServicePlatformGate

variable {m b : ByteArray}

theorem invoke (hm : PairedImage.accept m = true) (hb : PairedImage.accept b = true)
    (g : BootGate.Gate) (sw : Bool) (s : Backend.X64.XSt) (i : Bool)
    (u : Sys.X86Trap.St) (gf : Nat → Nat) :
    BootIDT.invoke m (BootGate.vector g) sw s i u gf =
      BootIDT.invoke b (BootGate.vector g) sw s i u gf := by
  unfold BootIDT.invoke
  rw [BootIDT.selected hm, BootIDT.selected hb, PairedImage.interrupt_site hm,
    PairedImage.interrupt_site hb]

theorem restore (hm : PairedImage.accept m = true) (hb : PairedImage.accept b = true)
    (u : Sys.X86Trap.St) : BootRestore.execute m u = BootRestore.execute b u := by
  unfold BootRestore.execute
  rw [PairedImage.restore_site hm, PairedImage.restore_site hb]

-- Only the executing image needs certification here. The staged plan reads just CR3.
theorem resume (hm : PairedImage.accept m = true) (hb : PairedImage.accept b = true)
    (roots : ∀ t, Sys.KBootPages.jobCR3 m t = Sys.KBootPages.jobCR3 b t) (i : Bool) :
    BootTSS.resumeAt m (BootPair.token i) = some (BootTSS.planned b i) := by
  have _ := hb
  rw [BootTSS.selected hm]
  unfold BootTSS.planned
  rw [roots]

theorem launch (hm : PairedImage.accept m = true) (hb : PairedImage.accept b = true)
    (roots : ∀ t, Sys.KBootPages.jobCR3 m t = Sys.KBootPages.jobCR3 b t) :
    BootTSS.launch m = some (BootTSS.planned b false) := by
  have _ := hb
  rw [BootTSS.launched hm]
  unfold BootTSS.planned
  rw [roots]

end FormLang.Architecture.ServicePlatformGate
