import FormLang.Architecture.ServicePlatformIntFrame
import FormLang.Architecture.ServicePlatformUserTextWalk
import FormLang.Architecture.ServicePlatformStepMarks

namespace FormLang.Architecture.ServicePlatformIntMarks
open BootByteWalk hiding put
open ServicePlatformFirstWrites ServiceSupervisor ServicePlatformIntFrame
open ServicePlatformUserTextWalk renaming post → textPost

private theorem stack (m : Bytes) (p v : Nat) (hi : 0x106000 ≤ p) :
    postRam (put m p v) .a = put (postRam m .a) p v := by
  have step (r : Bytes) (b : Nat) (lt : b < 0x106000) :
      access (put r p v) b = put (access r b) p v := by
    funext j
    by_cases h : j = b
    · subst j
      rw [off (access r b) p v b (by omega)]
      simp only [access, mark, off r p v b (by omega)]
    · simp only [access, mark, ite_eq_right h, put]
  rw [postRam, step _ _ (by decide), step _ _ (by decide), step _ _ (by decide)]
  rfl

theorem commute (m : Bytes) {u : Sys.X86Trap.St} (top : 8*u.rsp0 = 0x10d000) :
    postRam (hardware m u) .a = hardware (postRam m .a) u := by
  simp only [hardware, top]
  iterate 5 rw [stack _ _ _ (by decide)]

theorem low (m : Bytes) (a : Nat) (ha : a < 0x103000) : textPost m .a a = m a := by
  have base : Sys.KBootPages.root .a * 4096 = 0x103000 := rfl
  simp only [textPost, base, access, mark, ite_eq_right (show a ≠ 0x103000 + 12288 by omega),
    ite_eq_right (show a ≠ 0x103000 + 8192 + 8 by omega),
    ite_eq_right (show a ≠ 0x103000 + 4096 by omega), ite_eq_right (Nat.ne_of_lt ha)]

private theorem swap (m : Bytes) (p q : Nat) :
    access (access m p) q = access (access m q) p := by
  by_cases h : p = q
  · rw [h]
  funext a
  by_cases hp : a = p
  · subst a; simp [access, mark, h]
  by_cases hq : a = q
  · subst a; simp [access, mark, Ne.symm h]
  simp [access, mark, hp, hq]

private theorem across (m : Bytes) : postRam (textPost m .a) .a = textPost (postRam m .a) .a := by
  have step (r : Bytes) (p : Nat) : postRam (access r p) .a = access (postRam r .a) p := by
    rw [postRam, swap r p, swap _ p, swap _ p]
    rfl
  simp only [textPost, step]

theorem saturated (t : Sys.KBootPages.Tenant) (m : Bytes) :
    let r := ServicePlatformFirstEffect.finalRam t m
    let n := textPost (textPost r .a) .a
    postRam n .a = n := by
  dsimp only [ServicePlatformFirstEffect.finalRam]
  rw [across, across]
  exact congrArg (fun r => textPost (textPost r .a) .a) (ServicePlatformStepMarks.repeated .a _ 1)

end FormLang.Architecture.ServicePlatformIntMarks
