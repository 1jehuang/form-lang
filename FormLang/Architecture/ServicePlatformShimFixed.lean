import FormLang.Architecture.ServicePlatformUserTextWalk

namespace FormLang.Architecture.ServicePlatformShimFixed
open Sys.KBootPages BootByteWalk ServicePlatformUserTextWalk

private def set (x : UInt8) := UInt8.ofNat (X86.setA x.toNat)

private theorem twice (x : UInt8) : set (set x) = set x := by
  apply UInt8.toNat_inj.mp
  simp only [set, UInt8.toNat_ofNat', X86.setA, X86.aBit, decide_eq_true_eq]
  (repeat' split) <;> omega

private theorem atByte (m : Bytes) (p a : Nat) :
    access m p a = if a = p then set (m a) else m a := by
  by_cases h : a = p <;> simp [access, mark, set, h]

private def hits (t : Tenant) (i a : Nat) : Prop :=
  let b := root t * 4096
  a = b+12288+8*i ∨ a = b+8192+8 ∨ a = b+4096 ∨ a = b

open Classical in
private theorem point (m : Bytes) (t : Tenant) (i a : Nat) :
    postAt m t i a = if hits t i a then set (m a) else m a := by
  simp only [postAt, atByte, hits, apply_ite set, twice, ite_self]
  (repeat' split) <;> simp_all

theorem idem (m : Bytes) (t : Tenant) (i : Nat) : postAt (postAt m t i) t i = postAt m t i := by
  funext a
  simp only [point]
  split <;> simp [twice]

theorem commute (m : Bytes) (t : Tenant) (i j : Nat) :
    postAt (postAt m t i) t j = postAt (postAt m t j) t i := by
  funext a
  simp only [point]
  (repeat' split) <;> rfl

theorem keep {m : Bytes} {t : Tenant} (fixed : ServicePlatformUserTextWalk.post m t = m) (i : Nat) :
    ServicePlatformUserTextWalk.post (postAt m t i) t = postAt m t i := by
  rw [← text_index, commute, text_index, fixed]

end FormLang.Architecture.ServicePlatformShimFixed
