import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldWalk
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServiceSupervisor ServicePlatformStepRead

structure Ready (m : Bytes) : Prop where
  tables : ServicePlatformUserTables.Tables m
  marked : postRam m .a = m

/-- Only bytes in the two table blocks matter, including the low A chain. -/
theorem Ready.frame {m n : Bytes} (h : Ready m)
    (same : ∀ a, (0x103000 ≤ a ∧ a < 0x107000) ∨ (0x10d000 ≤ a ∧ a < 0x111000) →
      n a = m a) : Ready n := by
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
    change access (access (access n 0x103000) 0x104000) 0x105000 a = n a
    by_cases ha : 0x103000 ≤ a ∧ a < 0x107000
    · have eq := congrFun h.marked a
      change access (access (access m 0x103000) 0x104000) 0x105000 a = m a at eq
      simpa only [access, mark, same a (.inl ha), same 0x103000 (by decide),
        same 0x104000 (by decide), same 0x105000 (by decide)] using eq
    · simp only [access, mark, ite_eq_right (show a ≠ 0x105000 by omega),
        ite_eq_right (show a ≠ 0x104000 by omega), ite_eq_right (show a ≠ 0x103000 by omega)]

theorem Ready.stack {m n : Bytes} (h : Ready m)
    (same : ∀ a, a < 0x10cf08 ∨ 0x10d000 ≤ a → n a = m a) : Ready n :=
  h.frame fun a ha => same a (by omega)

variable {B : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {ram b : Bytes} {x : XSt} {scratch : Sys.X86Trap.St}
  {t : Tenant} {o : ServicePlatformFirstResume.Output} {e : ServicePlatformIntRun.Event}

theorem initial (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) : Ready e.ram := by
  clear ret -- Delivery already carries the post-fetch invariant.
  have live : Ready (ServicePlatformFirst.afterFetch o.ram) := ⟨d.live.tables, d.live.marked⟩
  exact live.stack fun a ha => d.outside a (by omega)

theorem Ready.pull {m : Bytes} (h : Ready m) (pc n : Nat) (bs : ByteArray)
    (lo : pc+n ≤ 0x101000) (text : ServiceLoader.block m pc n = bs.data.toList) :
    ServicePlatformFirstResume.pull .a pc n m bs = some (bs,m) := by
  have fetch := (windowExact h.tables.valid .a pc n (.inl (by omega))).1
  have fixed : afterReads .a m n = m := by
    cases n with
    | zero => rfl
    | succ n => exact (ServicePlatformStepMarks.repeated .a m n).trans h.marked
  simp [ServicePlatformFirstResume.pull, fetch, fixed, text, guard]

end FormLang.Architecture.ServicePlatformYieldWalk
