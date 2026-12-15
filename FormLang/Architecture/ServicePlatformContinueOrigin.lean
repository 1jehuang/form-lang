import FormLang.Architecture.ServicePlatformContinueCall

namespace FormLang.Architecture.ServicePlatformContinueOrigin
open Backend.X64 Backend.X64ShippedAccept

/-- Every resumed B wrapper save reads the paired second job's original register. -/
theorem saved {B lsr v zr a scratch b z} {p : ServiceRun.Pair staged B lsr}
    (c : ServicePlatformContinueCall.Entered p v zr a scratch b z)
    (r : Nat) (mem : r ∈ Backend.X64.saved) : z.r r = p.d.guest.x.r r := by
  obtain ⟨y,_,post,regs⟩ := c.matchWarm
  have safe : ∀ i ∈ Backend.X64.saved, i ≠ 7 ∧ i ≠ 6 ∧ i ≠ 2 ∧ i ≠ 1 ∧ i ≠ RSP := by decide
  obtain ⟨h7,h6,h2,h1,sp⟩ := safe r mem
  have h := post.saved r h7 h6 h2 h1 sp
  simp only [ServicePlatformShimWarm.userAt, c.resumed.registers, XSt.r] at h
  exact (regs r).trans h

#print axioms saved
end FormLang.Architecture.ServicePlatformContinueOrigin
