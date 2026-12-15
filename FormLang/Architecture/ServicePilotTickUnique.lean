import FormLang.Architecture.ServicePilotTickSwitch
import FormLang.Architecture.ServicePilotTickComplete

namespace FormLang.Architecture.ServicePilotTickUnique
open Backend.X64
open ServicePilotInvokeSafety (SafeCall)
open ServiceResume (silent)

/-- Fixing the interrupt and scratch snapshot fixes both projections of the return. -/
theorem switched {ram s tick v pc x left w a w' a'}
    (h : ServicePilotTickSwitch.Switch ram s tick v pc x left w a)
    (r : ServicePilotTickSwitch.Switch ram s tick v pc x left w' a') :
    w = w' ∧ a = a' := by
  obtain ⟨i,d,t,p,l,f,rfl⟩ := h.path
  obtain ⟨i',d',t',p',l',f',rfl⟩ := r.path
  have hi := Option.some.inj ((p.charged.handler silent silent).symm.trans
    (p'.charged.handler silent silent))
  subst i'
  have hd := (ret_det (show fetchX Dispatch.program 24 = some .ret by rfl)
    p.dispatch.path p'.dispatch.path).1
  subst d'
  have ht := l.entered.trans l'.entered.symm
  have ha := Option.some.inj (f.execute.symm.trans f'.execute)
  subst t' a'
  exact ⟨rfl,rfl⟩

/-- The fixed live suffix determines the reset input and hence the caller output. -/
theorem completed {ram s prev q next b u z out m}
    {call : SafeCall ram s prev q next b u z out m} {v credit pc x k w o w' o'}
    (h : ServicePilotTickComplete.Completion call v credit pc x k w o)
    (r : ServicePilotTickComplete.Completion call v credit pc x k w' o') :
    w = w' ∧ o = o' := by
  have hw := (ServicePilotTickCuts.unique h.path r.path).2
  subst w'
  obtain ⟨y,p,f⟩ := h.done.target
  obtain ⟨y',p',f'⟩ := r.done.target
  have hy := (ret_det (show fetchX Scrub.reset 28 = some .ret by rfl) p p').1
  subst y'
  exact ⟨rfl,(Prod.mk.inj (Option.some.inj (f.symm.trans f'))).2⟩

#print axioms switched
#print axioms completed
end FormLang.Architecture.ServicePilotTickUnique
