import FormLang.Architecture.ServicePilotFaultBoundary
import FormLang.Architecture.ServicePilotFaultLive
import FormLang.Architecture.ServicePilotTickMaximum

namespace FormLang.Architecture.ServicePilotFaultRet
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotFaultPath (Covers Every)
open ServicePilotFaultBoundary (Boundary)
open ServicePilotTickMaximum (full)
open ServicePilotPrefixTimer (view)
open ServicePilotLoadedRun (load)
open ServicePilotWitnessElf (pilot)

private theorem endpoint {P v c pc x k p w n} (h : Every P v c pc x k p w n) :
    P v c p w (k+n) := by
  obtain ⟨_, _, _, tail, obs⟩ := h n (Nat.le_refl _)
  rw [Nat.sub_self] at tail
  cases tail
  exact obs

/-- Both restores leave RET pending. The guard fetch is an alternative at each
cut, not a fault caused by executing RET. -/
theorem at_ret {ram s prev q next b u z out m}
    {call : SafeCall ram s prev q next b u z out m} {f i last}
    (h : Covers call (full f i m) last (Boundary ram q)) (err : Nat) (gf : Nat → Nat) :
    ∀ credit ∈ [3,2,1], ∃ v x z, Boundary ram q v credit 0x2001a1 x m ∧
      ServicePilotFaultLive.Refusal x (ServicePilotDeliveredAD.fetchX x 0x202000)
        (view (load pilot ram) v x 0x202000) credit err gf z := by
  obtain ⟨pc,y,x,v,_,p,t,w,x',v',_,w',o,_,_,a,b',c⟩ := h
  rw [Nat.add_zero, Nat.sub_self] at c
  obtain ⟨_,_,pre,post,one⟩ := c 0 (Nat.le_refl _)
  cases pre
  cases post
  obtain ⟨_,_,pre,post,two⟩ := b' 0 (Nat.le_refl _)
  cases pre
  cases post
  have three := endpoint a
  rw [Nat.zero_add] at three
  intro credit mem
  have cut : ∃ v x, Boundary ram q v credit 0x2001a1 x m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨_,_,three⟩
    · exact ⟨_,_,two⟩
    · exact ⟨_,_,one⟩
  obtain ⟨v,x,obs⟩ := cut
  obtain ⟨z,refused⟩ := ServicePilotFaultLive.fetch obs.timer
    (obs.guard (a := 0x202000) (Nat.le_refl _) (by decide)).2 err gf
  exact ⟨v,x,z,obs,refused⟩

#print axioms at_ret
end FormLang.Architecture.ServicePilotFaultRet
