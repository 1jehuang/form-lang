import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldMatch
open Backend.X64 Backend.X64ShippedAccept BootByteWalk BootInterrupt BootPair BootCallSite

/-- Dispatch and the optional budget charge both miss the entire saved frame,
including vector and error, which are not part of `BootRestore.Retained`. -/
private theorem preserved {i : Bool} {x irq y z : XSt} {code u gf retire}
    (s : ServiceLoaderTrace.Yield staged i x u gf retire irq y z code)
    (p : Nat) (hp : BootInterrupt.frame i ≤ p) :
    (reload service z).m.mem p = (save irq).m.mem p := by
  obtain ⟨a,ha,r,_⟩ := to_call s.entry ServiceResume.silent retire
  rw [s.handled] at ha
  cases ha
  rw [s.live] at r
  have bounds : BootWrapped.stack i + 8 ≤ BootInterrupt.frame i ∧ 8*slot i < BootInterrupt.frame i ∧
      8*result < BootInterrupt.frame i ∧ token i + 40 < BootInterrupt.frame i := by cases i <;> decide
  rw [(ServiceResume.published r s.path).2 p (by omega) (by omega) (by omega), s.bypass]
  simp only [classify, set_mem]
  unfold charge
  split
  · rw [setM_mem, X86.upd, set_r, ite_eq_left rfl, (save_correct s.entry).active,
      ite_eq_right (show p ≠ token i + 40 by omega)]
    rw [set_mem]
  · rw [set_mem]

theorem frame_at (i : Bool) {x irq y z w v : XSt} {code u gf retire}
    (s : ServiceLoaderTrace.Yield staged i x u gf retire irq y z code)
    (m : ServicePlatformIntObserve.MatchAt i v irq)
    (pushed : ∀ k (hk : k < BootInterrupt.regs.length),
      w.m.mem (BootInterrupt.frame i + 120-8*(k+1)) = v.r BootInterrupt.regs[k])
    (fields : ∀ j, j < 7 → w.m.mem (BootInterrupt.frame i + 120+8*j) = v.m.mem (BootInterrupt.frame i + 120+8*j)) :
    ∀ j, j < 22 → w.m.mem (BootInterrupt.frame i+8*j) = (reload service z).m.mem (BootInterrupt.frame i+8*j) := by
  intro j hj
  rw [preserved s _ (by omega)]
  have saved := save_correct s.entry
  by_cases h : j < 15
  · have hk : 14-j < regs.length := by change 14-j < 15; omega
    rw [show BootInterrupt.frame i+8*j = BootInterrupt.frame i + 120-8*(14-j+1) by omega, pushed _ hk, m.regs]
    exact (saved.pushed _ hk).symm
  · have hk : j-15 < 7 := by omega
    rw [show BootInterrupt.frame i+8*j = BootInterrupt.frame i + 120+8*(j-15) by omega, fields _ hk, m.stack _ hk]
    have eq := saved.fields (8*(j-15))
    rw [s.entry.sp] at eq
    exact eq.symm

theorem frame {x irq y z w v : XSt} {code u gf retire}
    (s : ServiceLoaderTrace.Yield staged false x u gf retire irq y z code)
    (m : ServicePlatformIntObserve.Match v irq)
    (pushed : ∀ k (hk : k < BootInterrupt.regs.length),
      w.m.mem (0x10cfc8-8*(k+1)) = v.r BootInterrupt.regs[k])
    (fields : ∀ j, j < 7 → w.m.mem (0x10cfc8+8*j) = v.m.mem (0x10cfc8+8*j)) :
    ∀ j, j < 22 → w.m.mem (0x10cf50+8*j) = (reload service z).m.mem (0x10cf50+8*j) := by
  exact frame_at false s ⟨m.regs, m.df, m.current, m.stack, m.live⟩ pushed fields

end FormLang.Architecture.ServicePlatformYieldMatch
