import FormLang.Architecture.ServicePlatformYield

namespace FormLang.Architecture.ServicePlatformPeerData

/-- GDT, peer frame and shared shim bytes preserved from handoff. -/
def Kept (m ram : BootByteWalk.Bytes) : Prop :=
  ∀ a, (0x101070 ≤ a ∧ a < 0x1010b0) ∨ (0x113000 ≤ a ∧ a < 0x117000) ∨
    (0x200000 ≤ a ∧ a < 0x200050) → m a = ram a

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

private theorem shared {initial ram b : Bytes} {x : XSt} {ts : List Tenant} {t : Tenant} {scratch : St}
    {gf retire B lsr} {p : ServiceRun.Pair staged B lsr} {o : Output} {e : Event}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) (a : Nat)
    (key : (0x101070 ≤ a ∧ a < 0x1010b0) ∨ (0x200000 ≤ a ∧ a < 0x200050)) :
    e.ram a = ram a := by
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
    ServicePlatformUserSeed.unchanged _ _ _ (by omega) (by omega), untouched _ _ _ outside]
  let q := a - a % 8
  refine ServicePlatformInitBytes.readback ram x a ((f q ?_).trans ?_)
  · unfold ServicePlatformInitABI.Keep q
    omega
  refine ((ServicePlatformInitWarm.ready h).frame q (by unfold q; omega)).trans ?_
  have eq : (ServicePlatformCall.after ram).m.mem q =
      if q = 0x10cf48 then 0x10011b else word ram q := congrFun (ServicePlatformCall.issued h).mem q
  exact eq.trans (ite_eq_right (show q ≠ 0x10cf48 by unfold q; omega))

theorem kept {initial ram b : Bytes} {x : XSt} {ts : List Tenant} {t : Tenant} {scratch : St}
    {gf retire B lsr} {p : ServiceRun.Pair staged B lsr} {o : Output} {e : Event} {w : XSt}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (s : ServicePlatformYield.Selected ram x scratch gf retire p o e w) :
    Kept (ServicePlatformInitBytes.byte w) ram := by
  intro a key
  refine (s.live.outside a (by unfold ServicePlatformYieldPaid.Outside; omega)).trans ?_
  by_cases peer : 0x113000 ≤ a ∧ a < 0x117000
  · exact ServicePlatformYieldBytes.kept h f ret same s.delivered a (.inr (.inr peer))
  exact shared h f ret same s.delivered a (by omega)

open ServicePlatformYieldState (agree)
open ServicePlatformFirstData (replace)
variable {m ram initial : Bytes}

theorem Kept.root (l : Kept m ram) (h : ServicePlatform.Handoff initial ram) :
    word m 0x113008 = 0x10d000 := by
  refine (agree (m := ram) (fun j lo hi => l j (.inr (.inl (by omega))))).trans ?_
  have read (a : Nat) (ha : a = 0x113008) :
      word ram a = Sys.KBootPages.le staged (8192 + (a - 0x101000)) 8 := by
    have eq := ServiceLoader.cold staged_receipt ram a (by omega) (by omega)
    rw [ServicePlatform.reload h] at eq
    exact eq
  rw [read _ rfl, stagedView.le]
  decide +kernel

theorem Kept.frame (l : Kept m ram) (z : XSt) :
    BootRestore.Retained true (replace z ram) (replace z m) := by
  intro k hk
  change word m (BootInterrupt.frame true + 8*k) = word ram _
  rw [show BootInterrupt.frame true = 0x116f50 by rfl]
  exact agree (fun j lo hi => l j (.inr (.inl (by omega))))

theorem Kept.gdt (l : Kept m ram) (a : Nat) (lo : 0x101070 ≤ a) (hi : a+8 ≤ 0x1010b0) :
    word m a = word ram a :=
  agree (fun j _ _ => l j (.inl (by omega)))

theorem Kept.shim (l : Kept m ram) :
    ServiceLoader.block m 0x200000 80 = ServiceLoader.block ram 0x200000 80 := by
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext j
  exact l _ (.inr (.inr (by omega)))

#print axioms kept
#print axioms Kept.root
#print axioms Kept.frame
#print axioms Kept.gdt
#print axioms Kept.shim
end FormLang.Architecture.ServicePlatformPeerData
