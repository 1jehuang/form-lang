import FormLang.Architecture.ServicePlatformFirstEffect

/-! Exact byte effects of the ordered old, target, target walks and two stores, not cache state. -/
namespace FormLang.Architecture.ServicePlatformPeerEffect
open BootByteWalk hiding put
open ServiceSupervisor ServicePlatformFirstWrites

def publishedAt (i : Bool) (m : Bytes) :=
  put (postRam m (ServiceHandoff.jobId (!i))) 0x101128 (BootPair.token i)

def armedAt (i : Bool) (n : Bytes) :=
  put (postRam n (ServiceHandoff.jobId i)) 0x1010c4 (BootPair.token i + 16384)

def finalRamAt (i : Bool) (m : Bytes) :=
  postRam (armedAt i (publishedAt i m)) (ServiceHandoff.jobId i)

def published (m : Bytes) :=
  put (postRam m .a) 0x101128 0x113000

def armed (n : Bytes) := put (postRam n .b) 0x1010c4 0x117000

def finalRam (m : Bytes) :=
  postRam (armed (published m)) .b

private theorem idem (m : Bytes) (t : Sys.KBootPages.Tenant) :
    postRam (postRam m t) t = postRam m t :=
  ServicePlatformStepMarks.repeated t m 1

private theorem commute (t : Sys.KBootPages.Tenant) (m : Bytes) (p v : Nat) (low : p + 8 ≤ 0x103000) :
    postRam (put m p v) t = put (postRam m t) p v := by
  have step (r : Bytes) (b : Nat) (hi : 0x103000 ≤ b) :
      access (put r p v) b = put (access r b) p v := by
    funext j
    by_cases h : j = b
    · subst j
      rw [off (access r b) p v b (by omega)]
      simp only [access, mark, off r p v b (by omega)]
    · simp only [access, mark, ite_eq_right h, put]
  cases t <;> rw [postRam, step _ _ (by decide), step _ _ (by decide), step _ _ (by decide)]
  all_goals rfl

theorem canonical_at (i : Bool) (m) : finalRamAt i m =
    put (put (postRam (postRam m (ServiceHandoff.jobId (!i))) (ServiceHandoff.jobId i))
      0x101128 (BootPair.token i)) 0x1010c4 (BootPair.token i + 16384) := by
  rw [finalRamAt, armedAt, commute _ _ _ _ (by decide), idem, publishedAt,
    commute _ _ _ _ (by decide)]

theorem readback_at (i : Bool) (m) : word (finalRamAt i m) 0x101128 = (BootPair.token i) ∧
    word (finalRamAt i m) 0x1010c4 = (BootPair.token i + 16384) := by
  have above (r : Bytes) (p n : Nat) (hp : 0x1010cc ≤ p) :
      readLE (put r 0x1010c4 (BootPair.token i + 16384)) p n = readLE r p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => rw [readLE, readLE.eq_2 r p n, off _ _ _ p (by omega), ih _ (by omega)]
  rw [canonical_at]
  constructor
  · refine (above _ 0x101128 8 (by decide)).trans ?_
    refine (ServicePlatformFirstWrites.readback _ 0x101128 (BootPair.token i)).trans ?_
    cases i <;> rfl
  · rw [ServicePlatformFirstWrites.readback]
    cases i <;> rfl

theorem frame_at (i : Bool) (m) (a : Nat) (outside : ServicePlatformStepMemory.Outside a)
    (a1 : a < 0x101128 ∨ 0x101130 ≤ a) (a2 : a < 0x1010c4 ∨ 0x1010cc ≤ a) :
    finalRamAt i m a = m a := by
  have keep (r : Bytes) (u : Sys.KBootPages.Tenant) : postRam r u a = r a := by
    let b := Sys.KBootPages.root u * 4096
    change access (access (access r b) (b + 4096)) (b + 8192) a = r a
    simp only [access, mark, ite_eq_right (show a ≠ b + 8192 from outside u 2 (by decide)),
      ite_eq_right (show a ≠ b + 4096 from outside u 1 (by decide)),
      ite_eq_right (show a ≠ b by simpa [b] using outside u 0 (by decide))]
  rw [canonical_at, off _ _ _ a a2, off _ _ _ a a1, keep, keep]

theorem canonical (m) : finalRam m =
    put (put (postRam (postRam m .a) .b) 0x101128 0x113000) 0x1010c4 0x117000 :=
  canonical_at true m

theorem readback (m) : word (finalRam m) 0x101128 = 0x113000 ∧
    word (finalRam m) 0x1010c4 = 0x117000 :=
  readback_at true m

theorem frame (m) (a : Nat) (outside : ServicePlatformStepMemory.Outside a)
    (a1 : a < 0x101128 ∨ 0x101130 ≤ a) (a2 : a < 0x1010c4 ∨ 0x1010cc ≤ a) :
    finalRam m a = m a :=
  frame_at true m a outside a1 a2

end FormLang.Architecture.ServicePlatformPeerEffect
