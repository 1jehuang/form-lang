import FormLang.Architecture.ServicePilotTickEffect

namespace FormLang.Architecture.ServicePilotTickLoad
open Backend.X64 Sys.KBootPages
open BootCacheWalk (Ready)
open ServicePilotWitnessElf (pilot)
open ServicePilotTickAccess (Target)
open ServicePilotTickEffect (Effect)

variable {x y : XSt}

theorem load {rd ra : Nat} (a : ServicePilotTickUser.Agrees y x)
    (hy : Ready pilot .a y.m) (hx : Ready pilot .a x.m)
    (same : ∀ t p, privateByte t p → x.m.mem p = y.m.mem p) (reg : ra < 16)
    (t : Target y x false (y.r ra) 8) :
    Effect y x (exec1 (.ld rd ra) y) (exec1 (.ld rd ra) x) := by
  obtain ⟨p, own, ty, tx⟩ := t.both
  have cache := t.cache
  rw [← a.regs ra reg] at tx cache
  obtain ⟨_, ry, _, _, my⟩ := ServicePilotTickMemory.read (rd := rd) (ra := ra) hy ty
  obtain ⟨ready, rx, tlb, key, mx⟩ := ServicePilotTickMemory.read (rd := rd) (ra := ra) hx tx
  refine ⟨⟨?_, a.cf, a.zf, a.df⟩, ready, ?_, key, fun q h => .inl ⟨mx q h, my q h⟩⟩
  · intro i hi
    simp only [exec1, x86, XSt.r, rx, ry]
    exact (ServicePilotTickEffect.set (d := rd) a (same .a p own)).regs i hi
  · simp only [exec1, x86, tlb]
    exact cache

theorem pop {r : Nat} (a : ServicePilotTickUser.Agrees y x)
    (hy : Ready pilot .a y.m) (hx : Ready pilot .a x.m)
    (same : ∀ t p, privateByte t p → x.m.mem p = y.m.mem p)
    (t : Target y x false (y.r RSP) 8) :
    Effect y x (exec1 (.pop r) y) (exec1 (.pop r) x) := by
  have e := load (rd := r) a hy hx same (by decide : RSP < 16) t
  exact ⟨ServicePilotTickEffect.set (d := RSP) e.agrees
      (congrArg (· + 8) (a.regs RSP (by decide))),
    ServicePilotGprRestore.ready_withReg e.ready (exec1 (.pop r) x).m.reg,
    e.valid, e.key, e.memory⟩

end FormLang.Architecture.ServicePilotTickLoad
