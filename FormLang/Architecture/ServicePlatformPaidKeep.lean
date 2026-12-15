import FormLang.Architecture.ServicePlatformPaid
import FormLang.Architecture.ServicePlatformPaidAccounts
import FormLang.Architecture.ServicePlatformTerminal

namespace FormLang.Architecture.ServicePlatformPaidKeep
open Backend.X64ShippedAccept
open ServicePlatformPaid (Complete)
open ServicePlatformDoneLive (start Live)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntQuota (view)
open Sys.KBootQuota (Held)

/-- Every successful DONE prefix preserves both settled accounts and the terminal
memory guarantees, even if the new oracle stalls indefinitely. -/
theorem kept {initial ram x scratch gf retire B lsr j s last tenant r n l result out}
    {p : ServiceRun.Pair staged B lsr} (h : ServicePlatform.Handoff initial ram)
    (d : Complete ram x scratch gf retire p j s last tenant r n l result out)
    {oracle v m} (pre : ServicePlatformDoneStep.Path oracle (start result) v m) :
    ServicePlatformTerminal.Kept ram s last v ∧
      (∀ i, Held (view (byte v.x)) i 1 true ∧ BootQuotaChain.NoReplay (view (byte v.x)) i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,gate,two,_,_,_,_,cpu⟩ := d.chain
  obtain ⟨_,_,_,pair,_⟩ := two.settled.calls
  have ready := ServicePlatformSettleReady.ready two.settled.trace pair
  have live : Live (start result) := by
    refine ⟨?_,?_,(d.report.before 0 (Nat.lt_of_lt_of_le (by decide) d.report.bounds.1) _ (.refl _)).1⟩
    · simp only [start, cpu]
      exact ServicePlatformDoneEntry.dispatch ready two.branch
    · simp only [start, cpu]
      exact ServicePlatformPaidFinal.text h gate two
  have pc : (start result).pc = 0x101044 := by
    simp only [start, cpu]
    exact two.next
  have off := ServicePlatformDoneScope.frame live pc pre
  obtain ⟨wipe,a,b,tables,ext⟩ := ServicePlatformDoneFrame.retained_at
    d.wipe d.dead d.tables d.exterior off
  exact ⟨⟨wipe,a,b,tables,ext⟩,ServicePlatformPaidAccounts.retained d.closed off⟩

#print axioms kept
end FormLang.Architecture.ServicePlatformPaidKeep
