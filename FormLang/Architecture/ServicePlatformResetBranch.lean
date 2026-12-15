import FormLang.Architecture.ServicePlatformResetStep

namespace FormLang.Architecture.ServicePlatformResetBranch
open Backend.X64 ServicePlatformResetStep
open ServicePlatformFrontSave (flags)
open ServicePlatformFrontStep (cmp)

theorem branch {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m)
    (t : BootSerialReturn.S) (pc : t.pc = 0x100295)
    (vec : t.x.m.mem (t.x.r RSP + 120) = 129) :
    Path m t {t with x := flags (BootInterrupt.classify t.x) false false, pc := 0x1002fd} 7 := by
  obtain ⟨job, peer, zero, yieldCmp, je, timerCmp, jne⟩ := ServicePlatformResetDecode.classify txt
  cases t with
  | mk y p reads log =>
    change p = _ at pc
    subst p
    change y.m.mem (y.r RSP + 120) = 129 at vec
    let x := ((y.set 7 (y.r 3)).set 6 (y.m.mem (y.r 3 + 16))).set 2 0
    have regs : BootInterrupt.classify y = x := by
      unfold BootInterrupt.classify BootInterrupt.charge
      rw [vec]
      rfl
    dsimp only
    rw [regs]
    refine .step job (.step peer (.step zero (.step yieldCmp ?_)))
    change Path m ⟨cmp x (y.m.mem (y.r RSP + 120)) 128, 0x1002a7, reads, log⟩ _ 3
    rw [vec]
    refine .step je (.step timerCmp ?_)
    change Path m ⟨cmp x (y.m.mem (y.r RSP + 120)) 32, 0x1002af, reads, log⟩ _ 1
    rw [vec]
    exact .step jne (.refl _)

#print axioms branch
end FormLang.Architecture.ServicePlatformResetBranch
