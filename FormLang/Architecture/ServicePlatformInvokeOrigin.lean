import FormLang.Architecture.ServicePlatformShim

namespace FormLang.Architecture.ServicePlatformInvokeOrigin
open Backend.X64 Backend.X64ShippedAccept

/-- Every wrapper save reads the corresponding register of the paired first job. -/
theorem saved {ram x scratch gf retire B lsr o e w q d v out z}
    {p : ServiceRun.Pair staged B lsr}
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : Nat) (mem : r ∈ Backend.X64.saved) : z.r r = p.a.guest.x.r r := by
  obtain ⟨y,_,post,regs⟩ := c.matchWarm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,resume⟩ := c.resumed.joined ram
  have safe : ∀ i ∈ Backend.X64.saved, i ≠ 7 ∧ i ≠ 6 ∧ i ≠ 2 ∧ i ≠ 1 ∧ i ≠ RSP := by decide
  obtain ⟨a,b,d,e,s⟩ := safe r mem
  have h := post.saved r a b d e s
  simp only [ServicePlatformShimWarm.user, resume, XSt.r] at h
  exact (regs r).trans h

end FormLang.Architecture.ServicePlatformInvokeOrigin
