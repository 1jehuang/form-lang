import FormLang.Architecture.ServicePlatformIntDescriptor
import FormLang.Architecture.ServicePlatformFirstEffect
import FormLang.Architecture.ServicePlatformStepMarks

namespace FormLang.Architecture.ServicePlatformIntFreeze
open BootByteWalk

private theorem marks_low (ts : List Sys.KBootPages.Tenant) (m : Bytes) (a : Nat)
    (ha : a < 0x103000) : ServicePlatformStepMarks.marks ts m a = m a := by
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih =>
    exact (ih (ServiceSupervisor.postRam m t)).trans (ServicePlatformAccess.text m t a ha)

/-- Startup preserves low handoff bytes except for the two initialization words. -/
theorem before {initial ram : BootByteWalk.Bytes} {x : Backend.X64.XSt}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ts : List Sys.KBootPages.Tenant) (a : Nat) (ha : a < 0x103000)
    (out : a < 0x101000 ∨ 0x101010 ≤ a) :
    ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x) a = ram a := by
  rw [marks_low ts _ a ha]
  let p := a - a % 8
  have low : p < 0x103000 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
  refine ServicePlatformInitBytes.readback ram x a ((f p ?_).trans ?_)
  · unfold ServicePlatformInitABI.Keep p
    omega
  refine ((ServicePlatformInitWarm.ready h).frame p (.inl low)).trans ?_
  have eq : (ServicePlatformCall.after ram).m.mem p =
      if p = 0x10cf48 then 0x10011b else word ram p := congrFun (ServicePlatformCall.issued h).mem p
  exact eq.trans (ite_eq_right (show p ≠ 0x10cf48 by omega))

def Key (a : Nat) : Prop := (0x100229 ≤ a ∧ a < 0x100232) ∨
  (0x1010ae ≤ a ∧ a < 0x1010b8) ∨ (0x102800 ≤ a ∧ a < 0x102810)

/-- Preserve the three live ranges even if the startup's DMA batches
leave a different exterior. Nothing connects bytes outside these ranges. -/
theorem after {ram m n : Bytes}
    (same : ∀ a, a < 0x103000 → (a < 0x101000 ∨ 0x101010 ≤ a) → m a = ram a)
    (reach : ∀ a, Key a → n a = ServicePlatformIntDescriptor.overlay ram m a)
    (t : Sys.KBootPages.Tenant) (a : Nat) (key : Key a) :
    ServicePlatformFirstEffect.finalRam t n a = ServicePlatformIntDescriptor.overlay ram ram a := by
  have eq := reach a key
  unfold Key at key
  have outside : ServicePlatformStepMemory.Outside a := by
    intro u l _
    cases u <;> simp only [Sys.KBootPages.root] <;> omega
  rw [ServicePlatformFirstEffect.frame t _ a outside (by omega) (by omega),eq]
  exact ServicePlatformIntDescriptor.local_eq ram m ram a (same a (by omega) (by omega))

end FormLang.Architecture.ServicePlatformIntFreeze
