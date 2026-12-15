import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldWalk
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServiceSupervisor ServicePlatformStepRead

structure Ready (m : Bytes) (t : Tenant := .a) : Prop where
  tables : ServicePlatformUserTables.Tables m
  marked : postRam m t = m

/-- Only bytes in the two table blocks matter, including the selected low chain. -/
theorem Ready.frame {m n : Bytes} {t : Tenant} (h : Ready m t)
    (same : ∀ a, (0x103000 ≤ a ∧ a < 0x107000) ∨ (0x10d000 ≤ a ∧ a < 0x111000) →
      n a = m a) : Ready n t := by
  constructor
  · have read (p k : Nat) (span : (0x103000 ≤ p ∧ p+k ≤ 0x107000) ∨
        (0x10d000 ≤ p ∧ p+k ≤ 0x111000)) : readLE n p k = readLE m p k := by
      induction k generalizing p with
      | zero => rfl
      | succ k ih => rw [readLE, readLE.eq_2 m p k, same p (by omega), ih _ (by omega)]
    intro t l hl i hi
    have roots : root t = 259 ∨ root t = 269 := by cases t <;> decide
    rw [word, read _ 8 (by omega)]
    exact h.tables t l hl i hi
  · funext a
    let p := root t * 4096
    have roots : p = 0x103000 ∨ p = 0x10d000 := by cases t <;> decide
    change access (access (access n p) (p+4096)) (p+8192) a = n a
    by_cases ha : p ≤ a ∧ a < p+12288
    · have eq := congrFun h.marked a
      change access (access (access m p) (p+4096)) (p+8192) a = m a at eq
      simpa only [access, mark, same a (by omega), same p (by omega),
        same (p+4096) (by omega), same (p+8192) (by omega)] using eq
    · simp only [access, mark, ite_eq_right (show a ≠ p+8192 by omega),
        ite_eq_right (show a ≠ p+4096 by omega), ite_eq_right (show a ≠ p by omega)]

theorem Ready.stack {m n : Bytes} (h : Ready m)
    (same : ∀ a, a < 0x10cf08 ∨ 0x10d000 ≤ a → n a = m a) : Ready n :=
  h.frame fun a ha => same a (by omega)

theorem Ready.peer {m n : Bytes} (h : Ready m .b)
    (same : ∀ a, a < 0x116f08 ∨ 0x117000 ≤ a → n a = m a) : Ready n .b :=
  h.frame fun a ha => same a (by omega)

variable {B : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {ram b : Bytes} {x : XSt} {scratch : Sys.X86Trap.St}
  {t : Tenant} {o : ServicePlatformFirstResume.Output} {e : ServicePlatformIntRun.Event}

theorem initial (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) : Ready e.ram := by
  clear ret -- Delivery already carries the post-fetch invariant.
  have live : Ready (ServicePlatformFirst.afterFetch o.ram) := ⟨d.live.tables, d.live.marked⟩
  exact live.stack fun a ha => d.outside a (by omega)

theorem Ready.pull {m : Bytes} (h : Ready m t) (pc n : Nat) (bs : ByteArray)
    (lo : pc+n ≤ 0x101000) (text : ServiceLoader.block m pc n = bs.data.toList) :
    ServicePlatformFirstResume.pull t pc n m bs = some (bs,m) := by
  have fetch := (windowExact h.tables.valid t pc n (.inl (by omega))).1
  have fixed : afterReads t m n = m := by
    cases n with
    | zero => rfl
    | succ n => exact (ServicePlatformStepMarks.repeated t m n).trans h.marked
  simp [ServicePlatformFirstResume.pull, fetch, fixed, text, guard]

end FormLang.Architecture.ServicePlatformYieldWalk
