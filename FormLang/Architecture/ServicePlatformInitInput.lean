import FormLang.Architecture.ServicePlatformInitWarm
import FormLang.Architecture.ServicePlatformInitEntry
import FormLang.Architecture.ServicePlatformInitReset

/-! Project the warmed CALL state onto the reset ledger and retained loader words. -/
namespace FormLang.Architecture.ServicePlatformInitInput
open Backend.X64 BootByteWalk ServicePlatformInitReset

def input (ram : Bytes) := ServicePlatformInitWarm.warm (ServicePlatformCall.after ram)

private theorem readBound (ram : Bytes) (a n : Nat) : readLE ram a n < 256^n := by
  induction n generalizing a with
  | zero => simp [readLE]
  | succ n ih =>
    rw [readLE, Nat.pow_succ]
    have := ih (a+1)
    have := (ram a).toNat_lt
    omega

variable {initial ram : Bytes}

private theorem project (h : ServicePlatform.Handoff initial ram) (a : Nat)
    (lo : 0x106000 ≤ a) :
    (input ram).m.mem a = if a = 0x10cf48 then 0x10011b else word ram a := by
  refine ((ServicePlatformInitWarm.ready h).frame a (.inr lo)).trans ?_
  exact congrFun (ServicePlatformCall.issued h).mem a

private theorem fitsOf (ram : Bytes) (m : Nat → Nat)
    (same : ∀ a, 0x106000 ≤ a → m a = if a = 0x10cf48 then 0x10011b else word ram a) :
    Quota.Low.Fits (fun j => m (8*j)) := by
  intro j hj
  have lo : 0x10cf48 < 8*j := by
    rcases hj with rfl | range
    · decide
    · omega
  change m (8*j) < 2^64
  rw [same (8*j) (by omega), ite_eq_right (Nat.ne_of_gt lo)]
  exact readBound ram (8*j) 8

theorem fits (h : ServicePlatform.Handoff initial ram) : Quota.Low.Fits (ledger (input ram)) := by
  exact fitsOf ram (input ram).m.mem (project h)

theorem keep (h : ServicePlatform.Handoff initial ram) (a : Nat)
    (p : ServicePlatformInitEntry.Protected a) : (input ram).m.mem a = word ram a := by
  unfold ServicePlatformInitEntry.Protected at p
  exact (project h a (by omega)).trans (ite_eq_right (show a ≠ 0x10cf48 by omega))

private theorem gasOf (x : XSt) (j : Nat) (e : x.m.mem (8*j) = 1) : ledger x j = 1 := e

theorem gas (h : ServicePlatform.Handoff initial ram) (i : Bool) :
    ledger (input ram) (Sys.KBootQuota.data i+2) = 1 := by
  refine gasOf (input ram) (Sys.KBootQuota.data i+2) ?_
  exact (keep h (8*(Sys.KBootQuota.data i+2))
    (by cases i <;> unfold ServicePlatformInitEntry.Protected <;> decide)).trans
      (ServicePlatformInitEntry.gas h i)

theorem ret (h : ServicePlatform.Handoff initial ram) : (input ram).m.mem 0x10cf48 = 0x10011b := by
  exact (project h 0x10cf48 (by decide)).trans (ite_eq_left rfl)

end FormLang.Architecture.ServicePlatformInitInput
