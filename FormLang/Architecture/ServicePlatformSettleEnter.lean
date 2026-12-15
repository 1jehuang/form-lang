import FormLang.Architecture.ServicePlatformSettleABI

namespace FormLang.Architecture.ServicePlatformSettleEnter
open ServicePlatformSettleABI Backend.X64

theorem pushed {i x m} (s : State i x m) (pc : Nat) :
    (issue i x pc).r RSP = slot i ∧
    (∀ r, r ≠ RSP → (issue i x pc).r r = (Quota.Low.reenter i x).r r) ∧
    (issue i x pc).m.mem = X86.upd x.m.mem (slot i) pc ∧
    Dispatch.Low.Stable x (issue i x pc) := by
  let y := Quota.Low.reenter i (ServicePlatformInitABI.tested
    (Dispatch.Low.touch x (8*Sys.KBootQuota.saved i)))
  have sp : y.r RSP - 8 = slot i := by
    change x.r RSP - 8 = _
    rw [s.sp, Nat.add_sub_cancel]
  have h := BootCallSite.call_step y pc (by
    rw [sp]; exact s.all (slot i) (by cases i <;> decide) true)
  have st := h.2.2.2.2
  exact ⟨h.1.trans sp,h.2.1,by rw [← sp]; exact h.2.2.2.1,
    ⟨st.tlb,st.cr3,st.cpl,st.smap,st.ac,st.pkru⟩⟩

#print axioms pushed

theorem enter {i x m} (s : State i x m) (pc : Nat) :
    Quota.Low.Entry (issue i x pc) m i := by
  obtain ⟨sp,reg,mem,st⟩ := pushed s pc
  have bounds : 48 ≤ slot i ∧ slot i < 0x400000 := by cases i <;> decide
  refine ⟨by rw [sp]; exact bounds,?_,?_,reg 2 (by decide),reg 7 (by decide),
    (reg 6 (by decide)).trans s.reservation,?_,?_,?_,?_,s.fits⟩
  · intro k _ w
    rw [sp]; exact st.hit (s.all _ (by unfold X86.KBASE; omega) w)
  · intro p hp w
    exact st.hit (s.all p (by unfold X86.KBASE; omega) w)
  · rw [mem,← s.reservation]
    exact ite_eq_right (show 8*Sys.KBootQuota.saved i ≠ slot i by cases i <;> decide)
  · unfold Quota.Low.Outside; rw [sp]; cases i <;> decide
  · intro r q h
    by_cases eq : q = RSP
    · rw [eq,sp]; cases i <;> decide
    rw [reg q eq]
    simp only [Quota.Low.reenter,set_r,s.reservation]
    repeat' split
    all_goals first
      | decide
      | exact s.small
      | exact s.words r q h (by assumption) (by assumption) (by assumption)
  · intro j hj
    rw [mem,← s.view j hj]
    apply ite_eq_right
    unfold Quota.Low.Account Sys.KBootQuota.base at hj
    omega

#print axioms enter

end FormLang.Architecture.ServicePlatformSettleEnter
