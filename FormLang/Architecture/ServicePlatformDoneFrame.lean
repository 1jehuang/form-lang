import FormLang.Architecture.ServicePlatformDoneLive

namespace FormLang.Architecture.ServicePlatformDoneFrame
open Hardware
open Backend.X64ShippedAccept (staged)
open ServicePlatformDoneLive (Off start)
open ServicePlatformInitBytes (byte)
open Sys.KBootPages (root)

/-- Only the return word can change. Both tenants' tables and private
pages lie below it, and all eight bytes are reserved from DMA. -/
theorem retained {ram x scratch gf retire B lsr k j schedule last tenant r}
    {p : ServiceRun.Pair staged B lsr} {t : BootSerialReturn.S}
    (h : ServicePlatformFinal.Complete ram x scratch gf retire p k j schedule last tenant r)
    (o : Off (start r) t) :
    (∀ i a, Sys.KBootPages.privateByte i a → byte t.x a = 0) ∧
    t.x.m.mem 0x109000 = 0 ∧ t.x.m.mem 0x113000 = 0 ∧
    ServicePlatformUserTables.Tables (byte t.x) ∧
    ∀ i, ¬ ServicePlatform.reserved i →
      byte t.x i = (ServiceDma.run (ServicePlatformDma.requests last schedule) ram).1 i := by
  have bounds : 0x113008 ≤ BootWrapped.stack true ∧ BootWrapped.stack true + 8 ≤ 0x800000 := by
    decide
  have top : ∀ i, root i ≤ 269 := by intro i; cases i <;> decide
  refine ⟨?_, (o _ (by decide)).trans h.dead.1, (o _ (by decide)).trans h.dead.2, ?_, ?_⟩
  · intro i a ha
    have := top i
    exact (o.byte_eq a (.inl (by unfold Sys.KBootPages.privateByte at ha; omega))).trans (h.wipe i a ha)
  · intro i l hl n hn
    have same : BootByteWalk.word (byte t.x) ((root i + l)*4096 + 8*n) =
        BootByteWalk.word (byte r.cpu) ((root i + l)*4096 + 8*n) := by
      apply ServicePlatformYieldState.agree
      intro a lo hi
      have := top i
      exact o.byte_eq a (.inl (by omega))
    rw [same]
    exact h.tables i l hl n hn
  · intro i hi
    exact (o.byte_eq i (by unfold ServicePlatform.reserved at hi; omega)).trans (h.exterior i hi)

#print axioms retained
end FormLang.Architecture.ServicePlatformDoneFrame
