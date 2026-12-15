import FormLang.Architecture.ServicePlatformYield

namespace FormLang.Architecture.ServicePlatformPeerData

/-- GDT, peer frame and shared shim bytes preserved from handoff. -/
def Kept (m ram : BootByteWalk.Bytes) : Prop :=
  ∀ a, (0x101070 ≤ a ∧ a < 0x1010b0 ∧ (a < 0x10109a ∨ 0x1010a0 ≤ a)) ∨ (0x113000 ≤ a ∧ a < 0x117000) ∨
    (0x200000 ≤ a ∧ a < 0x200050) → m a = ram a

open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open Sys.KBootPages (Tenant)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)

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
  exact ServicePlatformYieldBytes.bounded h f ret same s.delivered a (by omega)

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

theorem Kept.gdt (l : Kept m ram) (a : Nat) (lo : 0x101070 ≤ a)
    (hi : a+8 ≤ 0x1010b0 ∧ (a+8 ≤ 0x10109a ∨ 0x1010a0 ≤ a)) :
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
