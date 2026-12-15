import FormLang.Backend.X64QuotaFinishPrice
import FormLang.Backend.X64QuotaStalePrice
import FormLang.Architecture.ServicePlatformPaidMilestone
import FormLang.Architecture.ServicePlatformPaidSelector
import FormLang.Architecture.ServicePlatformPaid

/-! Exact native settlement costs. The successful call takes all guards,
the stale call fails the epoch comparison. Both prices refer to the same
live runs, not another execution from a reference quota state. -/
namespace FormLang.Architecture.ServicePlatformPaidPrice
open Backend.X64 Sys.KBootQuota
open ServicePlatformSettleDecision (Returned)
open ServicePlatformSettleDispatch (Sent count)

private theorem billed {r i op pc x y m n bit k}
    (ret : Returned i op pc x y m n bit k) (call : Call r i op m n bit) :
    ∃ scratch, k = 7 + (Branch.bill (Quota.Low.source i op)
      (args scratch (arena m) 0 (m (Sys.KBootQuota.saved i)))).2 + 6 := by
  obtain ⟨_,⟨_,code,run,stop,_⟩,_⟩ := ret.path
  obtain ⟨_,path,_⟩ := Quota.Low.billed ret.entry call code.1
  exact ⟨_,(ret_det stop run path).2⟩

theorem native {lsr m x t j i y v z r f g} (s : Sent lsr m x t j i y v z r f g) :
    f = 140 ∧ g = 61 := by
  obtain ⟨_,_,_,pair,ok,deny⟩ := s.settled.calls
  have h := ServicePlatformPaidSelector.initial pair
  obtain ⟨rf,hf⟩ := billed pair.finish ok
  obtain ⟨rg,hg⟩ := billed pair.stale deny
  have finish := Quota.FinishPrice.price h (by simp [select, Isa.upd]) rf
  have stale := Quota.StalePrice.price pair.done (ServicePlatformPaidSelector.cur pair) rg
  unfold Quota.Low.source at hf hg
  rw [finish] at hf
  rw [stale] at hg
  exact ⟨hf,hg⟩

theorem handler {lsr m x t j i y v z r f g} (s : Sent lsr m x t j i y v z r f g) :
    count j f g = 12627 + j := by
  obtain ⟨rfl,rfl⟩ := native s
  exact (ServicePlatformPaidMilestone.costs s).2.2

theorem charges {ram x scratch gf retire B lsr j s last tenant r n l result out}
    {p : ServiceRun.Pair Backend.X64ShippedAccept.staged B lsr}
    (d : ServicePlatformPaid.Complete ram x scratch gf retire p j s last tenant r n l result out) :
    n = 12627 + p.a.m ∧ l = 12627 + p.d.m := by
  cases d.chain with
  | link _ _ _ _ one _ _ _ _ two a b _ _ _ =>
    exact ⟨a.trans (handler one),b.trans (handler two)⟩

#print axioms native
#print axioms handler
#print axioms charges
end FormLang.Architecture.ServicePlatformPaidPrice
