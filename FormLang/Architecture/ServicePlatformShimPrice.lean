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

/-- A's checked increment path: 45 body instructions, seven prologue and
    eight epilogue instructions. No RET, exit stores or interrupt included. -/
theorem price {x z n} (e : Low.Wrapper.Entry staged .a (job staged .a) x)
    (path : XSteps Invoke.program 0 x Low.Wrapper.exitPC z n) : n = 60 := by
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  exact (Low.Wrapper.paired_price (ServiceCertificate.inputs cert .a) e path).trans staged_cost

#print axioms body
#print axioms price
end FormLang.Architecture.ServicePlatformShimPrice
