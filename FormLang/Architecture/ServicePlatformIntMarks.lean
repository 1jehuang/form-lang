import FormLang.Architecture.ServicePlatformIntFrame
import FormLang.Architecture.ServicePlatformUserTextWalk
import FormLang.Architecture.ServicePlatformStepMarks

namespace FormLang.Architecture.ServicePlatformIntMarks
open BootByteWalk hiding put
open ServicePlatformFirstWrites ServiceSupervisor ServicePlatformIntFrame
open ServicePlatformUserTextWalk renaming post → textPost

private theorem stack (t : Sys.KBootPages.Tenant) (m : Bytes) (p v : Nat)
    (hi : Sys.KBootPages.root t * 4096 + 8192 < p) :
    postRam (put m p v) t = put (postRam m t) p v := by
  have step (r : Bytes) (b : Nat) (lt : b < p) :
      access (put r p v) b = put (access r b) p v := by
    funext j
    by_cases h : j = b
    · subst j
      rw [off (access r b) p v b (by omega)]
      simp only [access, mark, off r p v b (by omega)]
    · simp only [access, mark, ite_eq_right h, put]
  generalize hb : Sys.KBootPages.root t * 4096 = b at hi
  change access (access (access (put m p v) (Sys.KBootPages.root t * 4096))
    (Sys.KBootPages.root t * 4096 + 4096)) (Sys.KBootPages.root t * 4096 + 8192) = _
  rw [hb, step _ _ (by omega), step _ _ (by omega), step _ _ hi, ← hb]
  rfl

theorem commute_at (i : Bool) (m : Bytes) {u : Sys.X86Trap.St}
    (top : 8*u.rsp0 = BootPair.token i + 16384) :
    postRam (hardware m u) (ServiceHandoff.jobId i) =
      hardware (postRam m (ServiceHandoff.jobId i)) u := by
  simp only [hardware, top]
  iterate 5 rw [stack _ _ _ _ (by cases i <;> decide)]

theorem commute (m : Bytes) {u : Sys.X86Trap.St} (top : 8*u.rsp0 = 0x10d000) :
    postRam (hardware m u) .a = hardware (postRam m .a) u := by
  exact commute_at false m top

private theorem below (t : Sys.KBootPages.Tenant) (m : Bytes) (a : Nat)
    (ha : a < Sys.KBootPages.root t * 4096) : textPost m t a = m a := by
  dsimp only [textPost]
  generalize Sys.KBootPages.root t * 4096 = b at ha ⊢
  simp only [access, mark, ite_eq_right (show a ≠ b + 12288 by omega),
    ite_eq_right (show a ≠ b + 8192 + 8 by omega),
    ite_eq_right (show a ≠ b + 4096 by omega), ite_eq_right (Nat.ne_of_lt ha)]

theorem low (m : Bytes) (a : Nat) (ha : a < 0x103000) : textPost m .a a = m a :=
  below .a m a ha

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

private theorem across (t : Sys.KBootPages.Tenant) (m : Bytes) : postRam (textPost m t) t = textPost (postRam m t) t := by
  have step (r : Bytes) (p : Nat) : postRam (access r p) t = access (postRam r t) p := by
    rw [postRam, swap r p, swap _ p, swap _ p]
    rfl
  simp only [textPost, step]

theorem marked (t : Sys.KBootPages.Tenant) (m : Bytes) :
    let r := postRam m t
    let n := textPost (textPost r t) t
    postRam n t = n := by
  dsimp only
  rw [across, across]
  exact congrArg (fun r => textPost (textPost r t) t) (ServicePlatformStepMarks.repeated t m 1)

theorem saturated (t : Sys.KBootPages.Tenant) (m : Bytes) :
    let r := ServicePlatformFirstEffect.finalRam t m
    let n := textPost (textPost r .a) .a
    postRam n .a = n := by
  exact marked .a (ServicePlatformFirstEffect.armed (ServicePlatformFirstEffect.published t m))

end FormLang.Architecture.ServicePlatformIntMarks
