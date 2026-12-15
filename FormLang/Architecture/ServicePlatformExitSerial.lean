import FormLang.Architecture.ServicePlatformExitLink

/-! Physical bytes for the serial report after the exit stores, not an execution proof. -/
namespace FormLang.Architecture.ServicePlatformExitSerial
open Backend.X64 Backend.X64ShippedAccept BootByteWalk

def code (m : Bytes) := BootSerialReturn.window
  (BootSerialReturn.nats (ServiceLoader.block m 0x100383 138))
  (BootSerialReturn.nats (ServiceLoader.block m 0x101010 33))
  (BootSerialReturn.nats (ServiceLoader.block m 0x101031 19))

variable {initial ram m : Bytes} (h : ServicePlatform.Handoff initial ram)
  (keep : ∀ a, ServicePlatformExitBytes.Key a → m a = ServicePlatformIntDescriptor.overlay ram ram a)
include h keep

private theorem byte (a : Nat)
    (range : (0x100000 ≤ a ∧ a < 0x100db4) ∨ (0x101010 ≤ a ∧ a < 0x1010b8 ∧ (a < 0x10109a ∨ 0x1010a0 ≤ a))) :
    m a = staged[a-0xff000]?.getD 0 := by
  have key : ServicePlatformExitBytes.Key a := by unfold ServicePlatformExitBytes.Key; omega
  rw [keep a key, ServicePlatformIntDescriptor.off _ _ a (by omega)]
  have eq := congrFun (ServicePlatform.reload h) a
  rw [ServiceLoader.byte staged_receipt, ite_eq_right (by omega), ite_eq_right (by omega)] at eq
  rcases range with t | d
  · rw [ite_eq_right (by omega), ite_eq_left t, show 0x1000+(a-0x100000) = a-0xff000 by omega] at eq
    exact eq.symm
  · rw [ite_eq_left (by omega), show 0x2000+(a-0x101000) = a-0xff000 by omega] at eq
    exact eq.symm

theorem text : ServicePlatformYieldText.Text m :=
  fun a lo hi => byte h keep a (.inl ⟨lo,hi⟩)

theorem slice (a n : Nat) (range : (0x1000 ≤ a ∧ a+n ≤ 0x1db4) ∨
    (0x2010 ≤ a ∧ a+n ≤ 0x20b8 ∧ (a+n ≤ 0x209a ∨ 0x20a0 ≤ a))) :
    ServiceLoader.block m (0xff000+a) n = BootSerialAccess.span staged a n := by
  have size : 0x191c2 ≤ staged.size := by
    have ok := staged_receipt
    simp only [Receipt.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  refine ServiceLoader.block_eq (by omega) ?_
  intro j hj
  rw [byte h keep _ (by omega), show 0xff000+a+j-0xff000 = a+j by omega]

theorem linked : code m = BootSerialReturn.code staged := by
  unfold code BootSerialReturn.code
  rw [← slice h keep 0x1383 138 (by decide), ← slice h keep 0x2010 33 (by decide),
    ← slice h keep 0x2031 19 (by decide)]
  <;> rfl

#print axioms text
#print axioms slice
#print axioms linked
end FormLang.Architecture.ServicePlatformExitSerial
