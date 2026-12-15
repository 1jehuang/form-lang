import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldBytes
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open Sys.KBootPages (Tenant)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)

private theorem untouched (ts : List Tenant) (m : Bytes) (a : Nat)
    (outside : ServicePlatformStepMemory.Outside a) :
    ServicePlatformStepMarks.marks ts m a = m a := by
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih =>
    refine (ih (ServiceSupervisor.postRam m t)).trans ?_
    let base := Sys.KBootPages.root t * 4096
    change access (access (access m base) (base + 4096)) (base + 8192) a = m a
    simp only [base, access, mark,
      ite_eq_right (show a ≠ Sys.KBootPages.root t * 4096 + 8192 from outside t 2 (by decide)),
      ite_eq_right (show a ≠ Sys.KBootPages.root t * 4096 + 4096 from outside t 1 (by decide)),
      ite_eq_right (show a ≠ Sys.KBootPages.root t * 4096 by simpa using outside t 0 (by decide))]

private theorem preserved {initial ram b : Bytes} {x : XSt} {ts : List Tenant} {t : Tenant} {scratch : St}
    {gf retire B lsr} {p : ServiceRun.Pair staged B lsr} {o : Output} {e : Event}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) (a : Nat)
    (key : ( ((0x100000 ≤ a ∧ a < 0x101000) ∨ (0x109000 ≤ a ∧ a < 0x10cf08) ∨
      (0x113000 ≤ a ∧ a < 0x117000)) ∨ (0x101070 ≤ a ∧ a < 0x1010b0 ∧ (a < 0x10109a ∨ 0x1010a0 ≤ a)) ∨
      (0x200000 ≤ a ∧ a < 0x2001c2)) ∨
      ((0x107000 ≤ a ∧ a < 0x108000) ∨ (0x111000 ≤ a ∧ a < 0x112000))) : e.ram a = ram a := by
  have outside : ServicePlatformStepMemory.Outside a := by
    intro u l hl
    cases u <;> simp only [Sys.KBootPages.root] <;> omega
  have fetch (m : Bytes) : ServicePlatformUserTextWalk.post m .a a = m a := by
    have step (n : Bytes) (p : Nat) (lo : 0x103000 ≤ p) (hi : p ≤ 0x106000) :
        access n p a = n a := by
      simp only [access, mark, ite_eq_right (show a ≠ p by omega)]
    unfold ServicePlatformUserTextWalk.post
    iterate 4 rw [step _ _ (by decide) (by decide)]
  rw [d.outside a (by omega), ServicePlatformFirst.afterFetch, fetch, fetch, ret.bytes,
    ServicePlatformFirstEffect.frame _ _ _ outside (by omega) (by omega),
    same a (by unfold ServicePlatform.reserved; omega),
    ServicePlatformUserSeed.unchanged _ _ _ (by omega) (by omega) (by omega), untouched _ _ _ outside]
  let q := a - a % 8
  refine ServicePlatformInitBytes.readback ram x a ((f q ?_).trans ?_)
  · unfold ServicePlatformInitABI.Keep q
    omega
  refine ((ServicePlatformInitWarm.ready h).frame q (by unfold q; omega)).trans ?_
  have eq : (ServicePlatformCall.after ram).m.mem q =
      if q = 0x10cf48 then 0x10011b else word ram q := congrFun (ServicePlatformCall.issued h).mem q
  exact eq.trans (ite_eq_right (show q ≠ 0x10cf48 by unfold q; omega))

theorem bounded {initial ram b : Bytes} {x : XSt} {ts : List Tenant} {t : Tenant} {scratch : St}
    {gf retire B lsr} {p : ServiceRun.Pair staged B lsr} {o : Output} {e : Event}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) (a : Nat)
    (key : ((0x100000 ≤ a ∧ a < 0x101000) ∨ (0x109000 ≤ a ∧ a < 0x10cf08) ∨
      (0x113000 ≤ a ∧ a < 0x117000)) ∨ (0x101070 ≤ a ∧ a < 0x1010b0 ∧ (a < 0x10109a ∨ 0x1010a0 ≤ a)) ∨
      (0x200000 ≤ a ∧ a < 0x200050)) : e.ram a = ram a :=
  preserved h f ret same d a (.inl (by omega))

theorem user {initial ram b : Bytes} {x : XSt} {ts : List Tenant} {t : Tenant} {scratch : St}
    {gf retire B lsr} {p : ServiceRun.Pair staged B lsr} {o : Output} {e : Event}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) (a : Nat)
    (lo : 0x200000 ≤ a) (hi : a < 0x2001c2) : e.ram a = ram a :=
  preserved h f ret same d a (.inl (.inr (.inr ⟨lo,hi⟩)))

theorem data {initial ram b : Bytes} {x : XSt} {ts : List Tenant} {t : Tenant} {scratch : St}
    {gf retire B lsr} {p : ServiceRun.Pair staged B lsr} {o : Output} {e : Event}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) (a : Nat)
    (key : (0x107000 ≤ a ∧ a < 0x108000) ∨ (0x111000 ≤ a ∧ a < 0x112000)) : e.ram a = ram a :=
  preserved h f ret same d a (.inr key)

/-- Only reserved bytes must agree at the outer return, even with exterior traffic. -/
theorem kept {initial ram b : Bytes} {x : XSt} {ts : List Tenant} {t : Tenant} {scratch : St}
    {gf retire B lsr} {p : ServiceRun.Pair staged B lsr} {o : Output} {e : Event}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) (a : Nat)
    (key : (0x100000 ≤ a ∧ a < 0x101000) ∨ (0x109000 ≤ a ∧ a < 0x10cf08) ∨
      (0x113000 ≤ a ∧ a < 0x117000)) : e.ram a = ram a :=
  bounded h f ret same d a (.inl key)

#print axioms bounded
#print axioms user
#print axioms data
#print axioms kept
end FormLang.Architecture.ServicePlatformYieldBytes
