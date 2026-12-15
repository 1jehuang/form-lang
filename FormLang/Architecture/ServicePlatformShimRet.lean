import FormLang.Architecture.ServicePlatformShimReturn
import FormLang.Backend.X64GuestRetAccess

namespace FormLang.Architecture.ServicePlatformShimRet
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedPolicy
open Sys Sys.KBootPages Guest.Low.Wrapper ServicePlatformShimReturn

theorem returned {x z n} (e : Guest.Low.Wrapper.Entry staged .a (ServiceCertificate.job staged .a) x)
    (ra : x.m.mem (Guest.Shim.slotPA .a) = 0x200039) (h : ServicePlatformShimReturn.Published x z n) :
    Guest.RetAccess.Return .a z ∧ z.m.cr3 = x.m.cr3 := by
  have s := h.post.stable
  have stack : StackHit .a z.m := by
    simpa only [StackHit, X86.pcid, X86.allowed, s.tlb, s.cr3, s.cpl, s.smap, s.ac, s.pkru]
      using e.stack
  have rsp := h.post.stack.trans e.rsp
  have word : z.m.mem (Guest.Shim.slotPA .a) = 0x200039 :=
    (h.post.outside _ (Or.inr (Nat.le_refl _))).trans ra
  refine ⟨⟨h.post.atRet, s.cpl.trans e.hit.1, stack, rsp, h.post.slot, word, ?_, h.ret, ?_⟩, s.cr3⟩
  · rw [Guest.RetAccess.destination, h.post.slot]
    exact congrArg some word
  · change z.r RSP + 8 = _
    rw [rsp]

theorem words {x z n} (h : Published x z n) (wr : Guest.Exit.Writable .a x.m)
    (ptr : x.r 12 = Placement.dataVA .a) :
    ∀ j, Guest.Low.Wrapper.Outside .a j → j ≠ Placement.dataPA .a → j ≠ Placement.dataPA .a + 8 →
      (ServicePlatformShimReturn.publish z).m.mem j = x.m.mem j := by
  have s := h.post.stable
  have w : Guest.Exit.Writable .a z.m := by
    simpa only [Guest.Exit.Writable, X86.pcid, X86.allowed, s.tlb, s.cr3, s.cpl, s.smap,
      s.ac, s.pkru] using wr
  have ptr' : (exec1 .ret z).r 12 = Placement.dataVA .a :=
    (h.post.restored 12 (by decide)).trans ptr
  intro j outside ne₀ ne₈
  exact ((Guest.Exit.output (x := exec1 .ret z) w ptr').2.2 j ne₀ ne₈).trans
    (h.post.outside j outside)

#print axioms returned
#print axioms words
end FormLang.Architecture.ServicePlatformShimRet
