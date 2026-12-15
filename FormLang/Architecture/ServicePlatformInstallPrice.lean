import FormLang.Backend.X64QuotaFinishPrice
import FormLang.Architecture.ServicePlatformInstallDecision
import FormLang.Architecture.ServicePlatformLaunch

/-! Exact native price on the same startup state, independently of initial RAM, both launch witnesses and scratch. -/
namespace FormLang.Architecture.ServicePlatformInstallPrice
open Backend.X64 BootByteWalk
open Sys.KBootQuota (Launch)
open ServicePlatformSnapshot (image)

theorem lane {b i x z m n k r} (s : ServicePlatformInitABI.State x m)
    (path : ServicePlatformInitLane.Lane b i x z m n k) (start : Launch r m i n) : k = 280 := by
  obtain ⟨u,ra,rd,c,d,price⟩ := ServicePlatformInstallDecision.billed s path start
  unfold Quota.Low.source at price
  rw [Quota.FinishPrice.launch c ra,Quota.FinishPrice.launch d rd] at price
  exact price

theorem price {ram b r z k} (launch : ServicePlatformLaunch.Run ram b r z k) : k = 733 := by
  obtain ⟨y,v,p,w,u,n,a,d,body,_,_,count⟩ := launch.path
  rw [count, lane body.cleared body.first body.left, lane body.first.ready body.second body.right]

/-- 173 reset instructions, four successful 140-instruction calls, 44 caller
instructions and five RETs. The later switch is not part of these 782 steps. -/
theorem uniform {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    ∃ x, ∀ pad r, ServicePlatformLaunch.Run ram (image ram pad) r x 733 := by
  obtain ⟨x,k,launch⟩ := ServicePlatformLaunch.uniform h
  have e := price (launch ram id)
  subst k
  exact ⟨x,launch⟩

#print axioms lane
#print axioms price
#print axioms uniform
end FormLang.Architecture.ServicePlatformInstallPrice
