import FormLang.Architecture.ServicePlatformInitABI

namespace FormLang.Architecture.ServicePlatformInitPrepare
open ServicePlatformInitABI Backend.X64 Sys.KBootQuota

/-- Each store uses the byte address of its logical word. The reservation
value comes from the caller's physical gas word. -/
private theorem project {x m} (s : State x m) (i : Bool) (j : Nat)
    (old : x.m.mem (8*j) = m j) :
    (prepare x i).m.mem (8*j) = setup m i j := by
  have cur : 0x4001e0 = 8*(base + Sys.Kernel.CUR) := rfl
  have cap : 0x600200 + 56*i.toNat = 8*addr i := by cases i <;> rfl
  have slot : 0x101000 + 8*i.toNat = 8*Sys.KBootQuota.saved i := by cases i <;> rfl
  have recVal : 64 + 4*i.toNat = Sys.Kernel.rec (idOf i).val := by cases i <;> rfl
  simp only [prepare, flags, X86.upd, cur, cap, slot, recVal, s.gas, old, setup,
    Sys.KBootQuota.select, Isa.upd, Nat.mul_right_inj (by decide : 8 ≠ 0)]

theorem prepare_state {x m i} (s : ServicePlatformInitABI.State x m)
    (small : m (Sys.KBootQuota.data i+2) ≤ 256) :
    State (prepare x i) (Sys.KBootQuota.setup m i) ∧ Frame x (prepare x i) ∧
    Sys.KBootQuota.setup m i (Sys.KBootQuota.saved i) < 2^64 := by
  have bound : m (data i+2) + 1 < 2^64 := by omega
  refine ⟨⟨s.sp, s.stack, s.hot, ?_, fun j h => project s i j (s.view j h), ?_,
    fun k => project s i _ (s.gas k), fun k => project s i _ (s.reservation k)⟩, ?_, ?_⟩
  · intro r q h
    by_cases z : q = 0
    · subst q
      change x.m.mem (8*(data i+2)) + 1 < 2^64
      rw [s.gas]
      exact bound
    · simpa only [prepare, flags, XSt.r, XSt.set, X86.upd, ite_eq_right z] using s.words r q h
  · intro j h
    simp only [setup, Sys.KBootQuota.select, Isa.upd]
    split
    · exact bound
    split
    · decide
    split
    · cases i <;> decide
    exact s.fits j h
  · intro a ha
    unfold Keep at ha
    have le : i.toNat ≤ 1 := by cases i <;> decide
    simp only [prepare, flags, X86.upd, ite_eq_right (show a ≠ 0x101000 + 8*i.toNat by omega),
      ite_eq_right (show a ≠ 0x600200 + 56*i.toNat by omega), ite_eq_right (show a ≠ 0x4001e0 by omega)]
  · simpa only [setup, Isa.upd, ite_true] using bound

end FormLang.Architecture.ServicePlatformInitPrepare
