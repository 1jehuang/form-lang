import FormLang.Architecture.ServicePlatformDoneLive

namespace FormLang.Architecture.ServicePlatformDoneFrame
open Hardware
open Backend.X64ShippedAccept (staged)
open ServicePlatformDoneLive (Off start)
open ServicePlatformInitBytes (byte)
open Sys.KBootPages (root)

/-- Only the return word can change. Both tenants' tables and private
pages lie below it, and all eight bytes are reserved from DMA. -/
theorem retained_at {r : ServicePlatformFinalRun.End} {t : BootSerialReturn.S}
    {dev : BootByteWalk.Bytes}
    (wipe : ∀ i a, Sys.KBootPages.privateByte i a → byte r.cpu a = 0)
    (dead : r.cpu.m.mem 0x109000 = 0 ∧ r.cpu.m.mem 0x113000 = 0)
    (tables : ServicePlatformUserTables.Tables (byte r.cpu))
    (ext : ∀ i, ¬ ServicePlatform.reserved i → byte r.cpu i = dev i)
    (o : Off (start r) t) :
    (∀ i a, Sys.KBootPages.privateByte i a → byte t.x a = 0) ∧
    t.x.m.mem 0x109000 = 0 ∧ t.x.m.mem 0x113000 = 0 ∧
    ServicePlatformUserTables.Tables (byte t.x) ∧
    ∀ i, ¬ ServicePlatform.reserved i →
      byte t.x i = dev i := by
  have bounds : 0x113008 ≤ BootWrapped.stack true ∧ BootWrapped.stack true + 8 ≤ 0x800000 := by
    decide
  have top : ∀ i, root i ≤ 269 := by intro i; cases i <;> decide
  refine ⟨?_, (o _ (by decide)).trans dead.1, (o _ (by decide)).trans dead.2, ?_, ?_⟩
  · intro i a ha
    have := top i
    exact (o.byte_eq a (.inl (by unfold Sys.KBootPages.privateByte at ha; omega))).trans (wipe i a ha)
  · intro i l hl n hn
    have same : BootByteWalk.word (byte t.x) ((root i + l)*4096 + 8*n) =
        BootByteWalk.word (byte r.cpu) ((root i + l)*4096 + 8*n) := by
      apply ServicePlatformYieldState.agree
      intro a lo hi
      have := top i
      exact o.byte_eq a (.inl (by omega))
    rw [same]
    exact tables i l hl n hn
  · intro i hi
    exact (o.byte_eq i (by unfold ServicePlatform.reserved at hi; omega)).trans (ext i hi)

theorem retained {ram x scratch gf retire B lsr k j schedule last tenant r}
    {p : ServiceRun.Pair staged B lsr} {t : BootSerialReturn.S}
    (h : ServicePlatformFinal.Complete ram x scratch gf retire p k j schedule last tenant r)
    (o : Off (start r) t) :
    (∀ i a, Sys.KBootPages.privateByte i a → byte t.x a = 0) ∧
    t.x.m.mem 0x109000 = 0 ∧ t.x.m.mem 0x113000 = 0 ∧
    ServicePlatformUserTables.Tables (byte t.x) ∧
    ∀ i, ¬ ServicePlatform.reserved i →
      byte t.x i = (ServiceDma.run (ServicePlatformDma.requests last schedule) ram).1 i :=
  retained_at h.wipe h.dead h.tables h.exterior o

#print axioms retained_at
#print axioms retained
end FormLang.Architecture.ServicePlatformDoneFrame
