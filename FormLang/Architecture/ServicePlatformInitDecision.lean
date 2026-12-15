import FormLang.Architecture.ServicePlatformInitABI

namespace FormLang.Architecture.ServicePlatformInitDecision
open ServicePlatformInitABI Backend.X64

private theorem pushed {x m} (s : State x m) (i : Bool) (pc : Nat) :
    (issue x i pc).r RSP = 0x10cf38 ∧
    (∀ r, r ≠ RSP → (issue x i pc).r r = (Quota.Low.reenter i x).r r) ∧
    (issue x i pc).m.mem = X86.upd x.m.mem 0x10cf38 pc ∧
    Dispatch.Low.Stable x (issue x i pc) := by
  have sp : (Quota.Low.reenter i x).r RSP - 8 = 0x10cf38 := by
    change x.r RSP - 8 = _
    rw [s.sp]
  have h := BootCallSite.call_step (Quota.Low.reenter i x) pc (by
    rw [sp]; exact s.stack _ (by decide) (by decide) true)
  have st := h.2.2.2.2
  exact ⟨h.1.trans sp,h.2.1,by rw [← sp]; exact h.2.2.2.1,
    ⟨st.tlb,st.cr3,st.cpl,st.smap,st.ac,st.pkru⟩⟩

theorem issue_frame {x m} (s : State x m) (i : Bool) (pc : Nat) :
    (issue x i pc).r RSP = 0x10cf38 ∧ Frame x (issue x i pc) := by
  obtain ⟨sp,_,mem,_⟩ := pushed s i pc
  refine ⟨sp,?_⟩
  intro a ha
  rw [mem]
  exact ite_eq_right (show a ≠ 0x10cf38 by have := ha.2.2; omega)

#print axioms issue_frame

theorem enter {x m i} (s : State x m) (small : m (Sys.KBootQuota.saved i) < 2^64)
    (pc : Nat) : Quota.Low.Entry (issue x i pc) m i := by
  obtain ⟨sp,reg,mem,st⟩ := pushed s i pc
  refine ⟨by rw [sp]; decide,?_,fun p hp w => st.hit (s.hot p hp w),reg 2 (by decide),
    reg 7 (by decide),(reg 6 (by decide)).trans (s.reservation i),?_,?_,?_,?_,s.fits⟩
  · intro k hk w
    rw [sp]; exact st.hit (s.stack _ (by omega) (by omega) w)
  · rw [mem,← s.reservation i]
    exact ite_eq_right (show 8*Sys.KBootQuota.saved i ≠ 0x10cf38 by cases i <;> decide)
  · unfold Quota.Low.Outside; rw [sp]; cases i <;> decide
  · intro r q h
    by_cases eq : q = RSP
    · rw [eq,sp]; decide
    rw [reg q eq]
    simp only [Quota.Low.reenter,set_r,s.reservation]
    repeat' split
    all_goals first | decide | exact small | exact s.words r q h
  · intro j hj
    rw [mem,← s.view j hj]
    apply ite_eq_right
    unfold Quota.Low.Account Sys.KBootQuota.base at hj
    omega

theorem leave {x m i y n pc bit} (s : State x m)
    (low : ∀ j, j < Sys.KBootQuota.base → n j = m j)
    (post : Quota.Low.Post (issue x i pc) y i n bit) :
    Guest.RetAccess.destination y = some pc ∧ State (back y) n ∧
    Frame x (back y) ∧ (back y).r 0 = bit := by
  obtain ⟨sp,_,mem,st⟩ := pushed s i pc
  have stable := st.trans post.stable
  have rsp := post.stack.trans sp
  have below (a : Nat) (ha : a < 0x400000) : Quota.Low.Unchanged i a := by
    have bound : 0x80000 ≤ Sys.KBootQuota.addr i := by cases i <;> decide
    intro k _ _; omega
  have keep (a : Nat) (ha : a < 0x400000) (out : a < 0x10cf08 ∨ 0x10cf40 ≤ a) :
      y.m.mem a = x.m.mem a := by
    rw [post.frame a _ (below a ha),mem]
    · exact ite_eq_right (show a ≠ 0x10cf38 by omega)
    · unfold Quota.Low.Outside; rw [sp]; omega
  have popped : (back y).r RSP = 0x10cf40 := by
    change y.r RSP + 8 = _
    rw [rsp]
  refine ⟨?_,⟨popped,fun a l h w => stable.hit (s.stack a l h w),
    fun p hp w => stable.hit (s.hot p hp w),?_,fun j hj => post.view j hj,post.fits,?_,?_⟩,
    fun a h => keep a h.1 h.2.2,post.decision⟩
  · have hit := stable.hit (s.stack 0x10cf38 (by decide) (by decide) false)
    rw [Guest.RetAccess.destination,rsp,Dispatch.Low.translate hit]
    have word := post.frame 0x10cf38 (by unfold Quota.Low.Outside; rw [sp]; decide)
      (below _ (by decide))
    rw [mem] at word
    exact congrArg some word
  · intro r q h
    by_cases eq : q = RSP
    · rw [eq,popped]; decide
    simpa only [back,exec1,set_r,ite_eq_right eq] using post.regs r q h
  · intro j
    exact (keep _ (by cases j <;> decide) (by cases j <;> decide)).trans
      ((s.gas j).trans (low _ (by cases j <;> decide)).symm)
  · intro j
    exact (keep _ (by cases j <;> decide) (by cases j <;> decide)).trans
      ((s.reservation j).trans (low _ (by cases j <;> decide)).symm)

end FormLang.Architecture.ServicePlatformInitDecision
