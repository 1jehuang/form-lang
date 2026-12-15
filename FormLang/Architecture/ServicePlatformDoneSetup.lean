import FormLang.Architecture.ServicePlatformDoneLive

namespace FormLang.Architecture.ServicePlatformDoneSetup
open ServicePlatformDoneLive ServicePlatformDoneStep

theorem enter (lsr : Nat → Nat) {s : BootSerialReturn.S} (h : Live s) (pc : s.pc = 0x101044) :
    ∃ t, Path lsr s t 3 ∧ t.pc = 0x10105a ∧ t.x.r 6 = 0x100d94 ∧ t.x.r 3 = 16 ∧
      t.reads = s.reads ∧ t.log = s.log ∧ Live t ∧ Off s t := by
  obtain ⟨esi,ebx,go,_⟩ := ServicePlatformDoneDecode.sites h.text
  let a := act s 5 (.esi 0x100d94)
  let b := act a 5 (.ebx 16)
  have pa : a.pc = 0x101049 := by change s.pc + 5 = _; rw [pc]
  have pb : b.pc = 0x10104e := by change a.pc + 5 = _; rw [pa]
  have first := site lsr pc (by decide) esi
  have second := site lsr pa (by decide) ebx
  have third := site lsr pb (by decide) go
  refine ⟨act b 2 (.go 10), .step first (.step second (.one third)), ?_, rfl, rfl,
    rfl, rfl, ⟨⟨h.ready.sp,h.ready.df,h.ready.hit⟩,h.text,h.uart⟩, fun _ _ => rfl⟩
  change BootSerialReturn.jump (b.pc + 2) 10 = _
  rw [pb]
  rfl

#print axioms enter
end FormLang.Architecture.ServicePlatformDoneSetup
