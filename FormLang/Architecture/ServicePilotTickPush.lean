import FormLang.Architecture.ServicePilotTickEffect

namespace FormLang.Architecture.ServicePilotTickPush
open Backend.X64
open ServicePilotWitnessElf (pilot)

/-- PUSH reads its source after updating RSP, including when the source is RSP. -/
theorem push {x y : XSt} {r : Nat} (a : ServicePilotTickUser.Agrees y x)
    (hy : BootCacheWalk.Ready pilot .a y.m) (hx : BootCacheWalk.Ready pilot .a x.m)
    (reg : r < 16) (t : ServicePilotTickAccess.Target y x true (y.r RSP - 8) 8) :
    ServicePilotTickEffect.Effect y x (exec1 (.push r) y) (exec1 (.push r) x) := by
  obtain ⟨p, own, ty, tx⟩ := t.both
  simp only [exec1, a.regs RSP (by decide)]
  let v := y.r RSP - 8
  let u := y.set RSP v
  let w := x.set RSP v
  have agree : ServicePilotTickUser.Agrees u w := ServicePilotTickEffect.set a rfl
  have uy : BootCacheWalk.Ready pilot .a u.m := ServicePilotGprRestore.ready_withReg hy _
  have wx : BootCacheWalk.Ready pilot .a w.m := ServicePilotGprRestore.ready_withReg hx _
  obtain ⟨_, gu, _, _, mu⟩ := ServicePilotTickMemory.write (ra := RSP) (rs := r)
    (p := p) uy ty t.low
  obtain ⟨ready, gw, cache, key, mw⟩ := ServicePilotTickMemory.write (ra := RSP) (rs := r)
    (p := p) wx tx t.low
  refine ⟨⟨?_, a.cf, a.zf, a.df⟩, ready, ?_, key, ?_⟩
  · intro i hi
    exact (congrFun gw i).trans ((agree.regs i hi).trans (congrFun gu i).symm)
  · rw [show (x86 (.st RSP r) w).m.tlb = _ from cache]
    exact t.cache
  · intro b off
    specialize mw b off
    specialize mu b off
    simp only [X86.upd] at mw mu
    by_cases h : b = p
    · subst b
      simp only [ite_true] at mw mu
      exact Or.inr ⟨own, mw.trans ((agree.regs r reg).trans mu.symm)⟩
    · simp only [ite_eq_right h] at mw mu
      exact Or.inl ⟨mw, mu⟩

end FormLang.Architecture.ServicePilotTickPush
