import FormLang.Architecture.ServicePlatformResetStep

namespace FormLang.Architecture.ServicePlatformResetCuts
open Backend.X64 BootByteWalk ServicePlatformResetStep
open BootSerialReturn (S)

theorem exact {m : Bytes} {t : S} {x : XSt} :
    enter m t = some x ↔ ∃ u, Path m t u 15 ∧ u.pc = 0x100cb0 ∧ u.x = x := by
  constructor
  · intro h
    cases e : run m 15 t with
    | none => simp [enter,e] at h
    | some u =>
      refine ⟨u, ServicePlatformControl.replay.mp e, ?_⟩
      by_cases pc : u.pc = 0x100cb0 <;> simp [enter,e,guard,pc] at h ⊢
      exact h
      contradiction
  · rintro ⟨u,p,pc,rfl⟩
    exact entered p pc

/-- Both translation outcomes of the return-address store preserve these fields. -/
private theorem store (s : X86.MSt) :
    (X86.step (.st RSP 0) s).1.cr3 = s.cr3 ∧ (X86.step (.st RSP 0) s).1.reg = s.reg := by
  rw [X86.step]
  split <;> exact ⟨rfl,rfl⟩

theorem frame {m : Bytes} {t u : S} {j} (p : Path m t u j) :
    u.x.m.cr3 = t.x.m.cr3 ∧ u.x.df = t.x.df ∧ u.x.r 3 = t.x.r 3 := by
  induction p with
  | refl => exact ⟨rfl,rfl,rfl⟩
  | @step s t op len n _ _ ih =>
    cases op <;> try exact ih
    let a := s.x.set 0 (s.pc + len)
    have h := store (a.set RSP (a.r RSP - 8)).m
    exact ⟨ih.1.trans h.1, ih.2.1, ih.2.2.trans (congrFun h.2 3)⟩

/-- Any observed prefix of a successful entrance has the same remaining path. -/
theorem suffix {m : Bytes} {t u : S} {x : XSt} {j}
    (h : enter m t = some x) (p : Path m t u j) (hj : j ≤ 15) :
    ∃ v, Path m u v (15-j) ∧ v.pc = 0x100cb0 ∧ v.x = x := by
  obtain ⟨v,q,pc,hx⟩ := exact.mp h
  obtain ⟨w,a,b⟩ := ServicePlatformControl.split q j hj
  cases ServicePlatformControl.unique p a
  exact ⟨v,b,pc,hx⟩

#print axioms suffix
#print axioms exact
#print axioms frame
end FormLang.Architecture.ServicePlatformResetCuts
