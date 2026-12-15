import FormLang.Architecture.ServicePlatformShimReturn

namespace FormLang.Architecture.ServicePlatformShimPrice
open Backend.X64 Backend.X64ShippedAccept Guest PairedService
open Backend.X64ShippedPaired (staged_paired)
open ServiceCertificate (job)

/-- The paired guest body excludes the wrapper and the terminal RET. -/
theorem body {b tenant q x y n} (h : Input b tenant q) (e : Guest.Low.Entry b tenant q x)
    (path : XSteps guestProgram 0 x Low.stop y n) :
    n = 7 + Guest.meter q.input.toNat q.code := Low.paired_price h e path

private theorem staged_cost : 22 + meter (job staged .a).input.toNat (job staged .a).code = 60 := by
  simp only [job,ServiceCertificate.word,Sys.KBootPages.entry,stagedView.le]
  decide +kernel

private theorem second_cost : 22 + meter (job staged .b).input.toNat (job staged .b).code = 62 := by
  simp only [job,ServiceCertificate.word,Sys.KBootPages.entry,stagedView.le]
  decide +kernel

def count (t : Sys.KBootPages.Tenant) : Nat := match t with
  | .a => 60
  | .b => 62

/-- Exact wrapper length for either staged job, excluding RET. -/
theorem price_at (t : Sys.KBootPages.Tenant) {x z n}
    (e : Low.Wrapper.Entry staged t (job staged t) x)
    (path : XSteps Invoke.program 0 x Low.Wrapper.exitPC z n) : n = count t := by
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  refine (Low.Wrapper.paired_price (ServiceCertificate.inputs cert t) e path).trans ?_
  cases t with
  | a => exact staged_cost
  | b => exact second_cost

/-- A's checked increment path: 45 body instructions, seven prologue and
    eight epilogue instructions. No RET, exit stores or interrupt included. -/
theorem price {x z n} (e : Low.Wrapper.Entry staged .a (job staged .a) x)
    (path : XSteps Invoke.program 0 x Low.Wrapper.exitPC z n) : n = 60 :=
  price_at .a e path

#print axioms price_at
#print axioms body
#print axioms price
end FormLang.Architecture.ServicePlatformShimPrice
