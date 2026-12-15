import FormLang.Architecture.ServicePlatformShimHeader
import FormLang.Architecture.ServicePlatformShimGuards
import FormLang.Architecture.ServicePlatformShimCall
import FormLang.Architecture.ServicePlatformShimFrame

namespace FormLang.Architecture.ServicePlatformShimABI
open Backend.X64 Backend.X64ShippedAccept BootByteWalk

def result (x : XSt) (m : Bytes) :=
  ServicePlatformShimCall.target
    (ServicePlatformShimGuards.checked (ServicePlatformShimHeader.header x m))
    (ServicePlatformShimLive.data m)

private theorem targetReg (u : XSt) (b : Bytes) (i : Nat) :
    (ServicePlatformShimCall.target (ServicePlatformShimGuards.checked u) b).r i =
      if i = RSP then 0x204ff8 else if i = 6 then (u.r 12 + 24) / 8 else u.r i := by
  simp only [ServicePlatformShimCall.target, ServicePlatformShimCall.args,
    ServicePlatformFirstData.replace, Guest.Shim.shift, ServicePlatformShimGuards.checked,
    Guest.Shim.cmp, XSt.set, XSt.r, X86.upd, ↓reduceIte]
  split <;> simp_all

private theorem registers {x m y} (h : ServicePlatformShimLive.Live x m)
    (p : Guest.Shim.Post staged .a (ServiceCertificate.job staged .a) x y) (i : Nat) :
    (result x m).r i = y.r i := by
  obtain ⟨a,n,g⟩ := ServicePlatformShimHeader.arguments x m
  rw [result, targetReg]
  split
  · subst i; exact p.stack.symm
  rename_i sp
  split
  · subst i
    rw [ServicePlatformShimHeader.registers]
    change (x.r 12 + 24) / 8 = _
    rw [h.ptr]; exact p.ptr.symm
  rename_i six
  by_cases seven : i = 7
  · subst i; exact a.trans p.arg.symm
  by_cases two : i = 2
  · subst i; exact n.trans p.len.symm
  by_cases one : i = 1
  · subst i; exact g.trans p.gas.symm
  rw [ServicePlatformShimHeader.registers, ite_eq_right one, ite_eq_right two, ite_eq_right seven,
    p.saved i seven six two one sp]

theorem entry {x m y} (h : ServicePlatformShimLive.Live x m) (s : Guest.Call.Start staged .a x)
    (p : Guest.Shim.Post staged .a (ServiceCertificate.job staged .a) x y) (gp : x.r GP = 0) :
    let z := result x m
    Guest.Low.Wrapper.Entry staged .a (ServiceCertificate.job staged .a) z ∧
    Guest.Low.Entry staged .a (ServiceCertificate.job staged .a) z ∧
    (∀ i, z.r i = y.r i) ∧ z.m.mem = word (ServicePlatformShimLive.post m) ∧
    z.r 12 = Placement.dataVA .a ∧ z.m.mem (Guest.Shim.slotPA .a) = 0x200039 ∧
    Guest.Exit.Writable .a z.m := by
  intro z
  have r : ∀ i, z.r i = y.r i := registers h p
  have keep (i : Nat) (a : i ≠ 7) (b : i ≠ 6) (c : i ≠ 2) (d : i ≠ 1) (e : i ≠ RSP) :
      z.r i = x.r i := (r i).trans (p.saved i a b c d e)
  have zero := (keep GP (by decide) (by decide) (by decide) (by decide) (by decide)).trans gp
  have ptr := (keep 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ptr
  have low : Guest.Low.Entry staged .a (ServiceCertificate.job staged .a) z := by
    refine ⟨s.ready.hit, zero, (r 7).trans p.arg, (r 6).trans p.ptr, (r 2).trans p.len,
      (r 1).trans p.gas, fun i => (r i).symm ▸ p.fit i, ?_⟩
    intro j hj
    have bound := p.bounds.2.1
    rw [p.len] at bound
    have small : 3 + j < 512 := by omega
    rw [show Placement.dataPA .a + 24 + 8*j = Placement.dataPA .a + 8*(3+j) by omega]
    exact ServicePlatformShimFrame.pages h.pages .a _ small
  exact ⟨⟨low.hit, s.stack, (r RSP).trans p.stack, s.ready.df, low.arg, low.ptr, low.len,
    low.gas, low.fit, low.payload⟩, low, r, rfl, ptr,
    ServicePlatformShimStack.saved (ServicePlatformShimLive.data m) .a 0x200039, s.write⟩

#print axioms entry
end FormLang.Architecture.ServicePlatformShimABI
