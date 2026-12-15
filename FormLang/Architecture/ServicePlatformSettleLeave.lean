import FormLang.Architecture.ServicePlatformSettleEnter

namespace FormLang.Architecture.ServicePlatformSettleLeave
open ServicePlatformSettleABI Backend.X64
open ServicePlatformInitABI (back)

theorem leave {i x m y n pc bit} (s : State i x m)
    (low : ∀ j, j < Sys.KBootQuota.base → n j = m j)
    (post : Quota.Low.Post (issue i x pc) y i n bit) :
    Guest.RetAccess.destination y = some pc ∧ State i (back y) n ∧
    Frame i x (back y) ∧ (back y).r 0 = bit ∧ Dispatch.Low.Stable x (back y) := by
  obtain ⟨sp,_,mem,st⟩ := ServicePlatformSettleEnter.pushed s pc
  have stable := st.trans post.stable
  have rsp := post.stack.trans sp
  have below (a : Nat) (ha : a < 0x400000) : Quota.Low.Unchanged i a := by
    have bound : 0x80000 ≤ Sys.KBootQuota.addr i := by cases i <;> decide
    intro k _ _; omega
  have keep (a : Nat) (ha : a < 0x400000) (out : a < slot i - 48 ∨ slot i + 8 ≤ a) :
      y.m.mem a = x.m.mem a := by
    rw [post.frame a _ (below a ha),mem]
    · exact ite_eq_right (show a ≠ (slot i) by omega)
    · unfold Quota.Low.Outside; rw [sp]; omega
  have popped : (back y).r RSP = slot i + 8 := by
    change y.r RSP + 8 = _
    rw [rsp]
  have saved := low (Sys.KBootQuota.saved i) (by cases i <;> decide)
  refine ⟨?_,⟨popped,fun a h w => stable.hit (s.all a h w),?_,post.view,post.fits,?_,?_⟩,
    keep,post.decision,⟨stable.tlb,stable.cr3,stable.cpl,stable.smap,stable.ac,stable.pkru⟩⟩
  · have hit := stable.hit (s.all (slot i) (by cases i <;> decide) false)
    rw [Guest.RetAccess.destination,rsp,Dispatch.Low.translate hit]
    have word := post.frame (slot i) (by unfold Quota.Low.Outside; rw [sp]; cases i <;> decide)
      (below _ (by cases i <;> decide))
    rw [mem] at word
    simpa only [X86.upd, ite_true] using congrArg some word
  · intro r q h _ _ _
    by_cases eq : q = RSP
    · rw [eq,popped]; cases i <;> decide
    simpa only [back,exec1,set_r,ite_eq_right eq] using post.regs r q h
  · exact (keep _ (by cases i <;> decide) (by cases i <;> decide)).trans
      (s.reservation.trans saved.symm)
  · rw [saved]; exact s.small

#print axioms leave

end FormLang.Architecture.ServicePlatformSettleLeave
