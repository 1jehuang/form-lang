import FormLang.Architecture.ServicePlatformDoneLive

namespace FormLang.Architecture.ServicePlatformDoneExit
open ServicePlatformDoneLive ServicePlatformDoneStep

/-- MOV and OUT reach the exit write. The separate HLT step models only
fallthrough if the device lets execution continue, not a physical halt. -/
theorem exit (lsr : Nat → Nat) {s : BootSerialReturn.S} (h : Live s)
    (pc : s.pc = 0x101066) (status : s.x.r 3 = 16) :
    ∃ t u, Path lsr s t 2 ∧ t.pc = 0x10106a ∧ t.log = s.log ++ [.wr 0xf4 16] ∧
      t.reads = s.reads ∧ t.x.r 0 = 16 ∧ Off s t ∧
      ServicePlatformDoneStep.step lsr t = some u ∧ u.pc = 0x10106b ∧
      u.log = t.log ∧ u.reads = t.reads ∧ u.x = t.x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,mov,out,halt⟩ := ServicePlatformDoneDecode.sites h.text
  let m := act s 2 .copy
  let t := act m 2 (.out 0xf4)
  have pm : m.pc = 0x101068 := by change s.pc + 2 = _; rw [pc]
  have pt : t.pc = 0x10106a := by change m.pc + 2 = _; rw [pm]
  have eax : m.x.r 0 = 16 := by change s.x.r 3 % 2^32 = _; rw [status]
  refine ⟨t, act t 1 .halt, .step (site lsr pc (by decide) mov)
    (.one (site lsr pm (by decide) out)), pt, ?_, rfl, eax, fun _ _ => rfl,
    site lsr pt (by decide) halt, ?_, rfl, rfl, rfl⟩
  · change s.log ++ [.wr 0xf4 (m.x.r 0 % 2^32)] = _
    rw [eax]
  · change t.pc + 1 = _
    rw [pt]

#print axioms exit
end FormLang.Architecture.ServicePlatformDoneExit
