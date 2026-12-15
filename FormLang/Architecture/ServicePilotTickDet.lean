import FormLang.Architecture.ServicePilotTickRound
import FormLang.Architecture.ServicePilotTickUnique

namespace FormLang.Architecture.ServicePilotTickDet
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotTickRound (Pattern Path Step)
open ServicePilotTickUnique (switched completed)

/-- With fixed cuts, follow the actual resumed states through each switch. -/
theorem path {ram s prev q next b u z out m y y'}
    {call : SafeCall ram s prev q next b u z out m} {t : Pattern m}
    (h : Path call t y) (i : Path call t y') : y = y' := by
  cases t with
  | quiet => exact (show y = next from h).trans (Eq.symm i)
  | once =>
    obtain ⟨_,_,_,_,f,_,_,c,rfl⟩ := h
    obtain ⟨_,_,_,_,g,_,_,e,rfl⟩ := i
    obtain ⟨rfl,rfl⟩ := ServicePilotTickCuts.unique f.ref g.ref
    obtain ⟨rfl,rfl⟩ := switched f.switched g.switched
    exact congrArg (ServicePilotTickRaw.result s prev q) (completed c e).2
  | twice =>
    obtain ⟨_,_,_,_,f,_,_,_,_,_,a,_,_,c,rfl⟩ := h
    obtain ⟨_,_,_,_,g,_,_,_,_,_,b,_,_,e,rfl⟩ := i
    obtain ⟨rfl,rfl⟩ := ServicePilotTickCuts.unique f.ref g.ref
    obtain ⟨rfl,rfl⟩ := switched f.switched g.switched
    obtain ⟨rfl,rfl⟩ := ServicePilotTickCuts.unique a.path b.path
    obtain ⟨rfl,rfl⟩ := switched a.switched b.switched
    exact congrArg (ServicePilotTickRaw.result s prev q) (completed c e).2

/-- Equal reference lengths select the same pattern from the common plan. -/
theorem unique {ram s plan x q y n d y' n' d'}
    (a : Step ram s plan x q y n d) (r : Step ram s plan x q y' n' d') :
    y = y' ∧ n = n' ∧ d = d' := by
  obtain ⟨_,_,_,_,_,c,h,rfl⟩ := a.witness
  obtain ⟨_,_,_,_,_,e,i,rfl⟩ := r.witness
  obtain ⟨rfl,rfl,rfl,rfl⟩ := c.execution.unique e.execution
  have hn := c.cost.trans e.cost.symm
  have hy := c.rawState.trans e.rawState.symm
  cases hn
  cases hy
  exact ⟨path h i,rfl,rfl⟩

#print axioms path
#print axioms unique
end FormLang.Architecture.ServicePilotTickDet
