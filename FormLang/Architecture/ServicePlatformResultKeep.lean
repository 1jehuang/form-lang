import FormLang.Architecture.ServicePlatformContinueCall

namespace FormLang.Architecture.ServicePlatformResultKeep
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceLoaderTrace (QuotaKey)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte)
open ServicePlatformContinueKeep (memory)

def Protected (j : Nat) :=
  (j < 0x111000 ∧ j ≠ 0x110010) ∨ (0x111010 ≤ j ∧ j < 0x112fc8) ∨ 0x112ff8 ≤ j

structure State (v zr : XSt) (a : ServicePlatformIntRun.Event) (m : Bytes) : Prop where
  held : Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) true 1 false
  wiped : ∀ j, Sys.KBootPages.privateByte .a j → m j = 0
  ledger : ∀ j, QuotaKey j → word m j = word (byte (output zr)) j
  saved : ∀ i j, j < 22 → word m (BootInterrupt.frame i+8*j) =
    word (byte (output zr)) (BootInterrupt.frame i+8*j)
  exterior : ∀ j, ¬ ServicePlatform.reserved j → m j = a.ram j
  ra : word m 0x112ff8 = 0x200039

variable {B : Nat} {lsr : Nat → Nat} {p : ServiceRun.Pair staged B lsr} {v zr z : XSt}
  {a : ServicePlatformIntRun.Event} {scratch : Sys.X86Trap.St} {b : ServicePlatformFirstResume.Output}
  {m : Bytes}

theorem protect (c : ServicePlatformContinueCall.Entered p v zr a scratch b z)
    (sep : ∀ j, Protected j → m j = memory zr j) : State v zr a m := by
  have kept (j : Nat) (key : QuotaKey j) : word m j = word (memory zr) j := by
    apply ServicePlatformYieldState.agree
    intro k lo hi
    unfold QuotaKey at key
    exact sep k (by unfold Protected; omega)
  refine ⟨c.held.move ⟨?_,?_⟩, ?_, fun j key => (kept j key).trans
    (ServicePlatformContinueKeep.ledger zr j key), ?_, ?_, ?_⟩
  · exact kept (8*Sys.KBootQuota.saved true) (by unfold QuotaKey; decide)
  · intro k hk
    apply kept
    right; right; right
    simp only [show Sys.KBootQuota.addr true = 0xc0047 from rfl]; omega
  · intro j hj
    refine (sep j ?_).trans (c.wiped j hj)
    simp only [Sys.KBootPages.privateByte, Sys.KBootPages.root, Protected] at hj ⊢
    omega
  · intro i j hj
    refine Eq.trans ?_ (ServicePlatformContinueKeep.saved zr i j hj)
    apply ServicePlatformYieldState.agree
    intro k lo hi
    have bounds : BootInterrupt.frame i + 176 ≤ 0x110010 ∨ 0x112ff8 ≤ BootInterrupt.frame i := by
      cases i <;> decide
    exact sep k (by unfold Protected; omega)
  · intro j outside
    refine (sep j ?_).trans (ServicePlatformContinueKeep.exterior c.resumed j outside)
    unfold ServicePlatform.reserved at outside
    unfold Protected
    omega
  · have ret := c.ret
    rw [c.words] at ret
    refine Eq.trans (b := word (memory zr) 0x112ff8) ?_ ret
    apply ServicePlatformYieldState.agree
    exact fun j lo _ => sep j (.inr (.inr lo))

#print axioms protect
end FormLang.Architecture.ServicePlatformResultKeep
