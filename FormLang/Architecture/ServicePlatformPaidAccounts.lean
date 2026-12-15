import FormLang.Architecture.ServicePlatformSettleRows
import FormLang.Architecture.ServicePlatformDoneLive

namespace FormLang.Architecture.ServicePlatformPaidAccounts
open ServicePlatformIntQuota (view)
open Sys.KBootQuota (Held Same addr saved)
open ServicePlatformInitBytes (byte)
open ServicePlatformDoneLive (Off start)

variable {r : ServicePlatformFinalRun.End} {t : BootSerialReturn.S}

/-- The saved reservation lies below the DONE stack slot and the account above it. -/
theorem same (o : Off (start r) t) (i : Bool) :
    Same i (view (byte r.cpu)) (view (byte t.x)) := by
  constructor
  · apply ServicePlatformYieldState.agree
    intro j _ hi
    have sep : 8 * saved i + 8 ≤ BootWrapped.stack true := by cases i <;> decide
    exact o.byte_eq j (.inl (Nat.lt_of_lt_of_le hi sep))
  · intro k _
    apply ServicePlatformYieldState.agree
    intro j lo _
    have sep : BootWrapped.stack true + 8 ≤ 8 * addr i := by cases i <;> decide
    exact o.byte_eq j (.inr (by omega))

theorem retained
    (closed : ∀ i, Held (view (byte r.cpu)) i 1 true ∧ BootQuotaChain.NoReplay (view (byte r.cpu)) i)
    (o : Off (start r) t) :
    ∀ i, Held (view (byte t.x)) i 1 true ∧ BootQuotaChain.NoReplay (view (byte t.x)) i := by
  intro i
  have live := (closed i).1.move (same o i)
  exact ⟨live, BootQuotaChain.noReplay live⟩

#print axioms same
#print axioms retained
end FormLang.Architecture.ServicePlatformPaidAccounts
