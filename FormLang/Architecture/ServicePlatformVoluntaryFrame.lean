import FormLang.Architecture.ServicePlatformFrontFields

namespace FormLang.Architecture.ServicePlatformVoluntaryFrame
open Backend.X64 Backend.X64.Dispatch BootInterrupt BootWrapped ServicePlatformFrontFields

private theorem called {x i} (h : Incoming x i) :
    let y := ServicePlatformRouteSample.called x
    y.m.mem = X86.upd (save x).m.mem (stack i) 0x100295 ∧ y.df = false ∧
    (∀ j, j ≠ RSP → j ≠ 3 → y.r j = (save x).r j) := by
  have s := save_correct h
  unfold ServicePlatformRouteSample.called BootTraceSample.entry
  generalize save x = z at s ⊢
  let a := z.set 3 (z.m.mem current)
  have sp : a.r RSP - 8 = stack i := by
    change z.r RSP - 8 = _
    rw [s.sp, BootInterrupt.frame, Nat.add_sub_cancel]
  obtain ⟨_,r,d,m,_⟩ := BootCallSite.call_step a BootSerialAccess.outer.ra (by rw [sp]; exact s.stackPage true)
  rw [sp] at m
  refine ⟨m, d.trans s.df, fun j hj h3 => (r j hj).trans ?_⟩
  simp [a, h3]

theorem saved {x i} (h : BootInterrupt.Incoming x i) :
    let y := ServicePlatformFrontFields.cpu x
    y.m.mem (BootWrapped.stack i) = 0x100295 ∧
    (∀ k (hk : k < BootInterrupt.regs.length),
      y.m.mem (BootInterrupt.frame i+120-8*(k+1)) = x.r BootInterrupt.regs[k]) ∧
    (∀ a, a < BootWrapped.stack i ∨ BootInterrupt.frame i+120 ≤ a → y.m.mem a = x.m.mem a) := by
  have s := save_correct h
  have l : BootTraceSample.Layout x (ServicePlatformRouteSample.called x) i :=
    BootTraceSample.layout h BootSerialAccess.outer.ra
  have m := (called h).1
  unfold cpu
  generalize ServicePlatformRouteSample.called x = y at m l ⊢
  simp only [ServicePlatformFrontSave.flags, XSt.set]
  refine ⟨by rw [m]; simp [X86.upd], ?_, ?_⟩
  · intro k hk
    have bound : k < 15 := hk
    rw [m, X86.upd, ite_eq_right (by unfold BootInterrupt.frame; omega)]
    exact s.pushed k hk
  · rintro a (ha | ha)
    · exact l.below a ha
    · rw [m, X86.upd, ite_eq_right (by unfold BootInterrupt.frame at ha; omega)]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
      have f := s.fields d
      rw [h.sp] at f
      exact f

private theorem preserved {x i} (h : Incoming x i) (j : Nat) (hj : j ≠ RSP) :
    (save x).r j = x.r j := by
  have sp : (cld x).r RSP = frame i + 120 := h.sp
  have hits (k) (hk : k < regs.length) : Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp]; change k < 15 at hk
    rw [show frame i + 120 - 8*(k+1) = frame i + (120 - 8*(k+1)) by omega]
    exact (BootInterrupt.operand_hits h).2.2 true _ (by omega)
  have bound : 8*regs.length ≤ (cld x).r RSP := by rw [sp]; change 120 ≤ _; omega
  exact ((Low.pushes regs (cld x) (by decide) bound hits).1 j).trans (ite_eq_right hj)

private theorem finish {x z : XSt} {i : Bool} (h : Incoming x i)
    (l : BootTraceSample.Layout x z i) (d : z.df = false)
    (r : ∀ j, j ≠ RSP → j ≠ 3 → z.r j = (save x).r j) :
    let y := ServicePlatformFrontSave.flags (z.set 0 x.m.cr3) false false
    y.r RSP = BootWrapped.stack i ∧ y.r 0 = x.m.cr3 ∧ y.r 3 = BootPair.token i ∧
    y.df = false ∧ (∀ j, j ≠ RSP → j ≠ 0 → j ≠ 3 → y.r j = x.r j) := by
  refine ⟨l.sp, rfl, l.job, d, ?_⟩
  intro j hj h0 h3
  change (z.set 0 x.m.cr3).r j = _
  simp [h0, r j hj h3, preserved h j hj]

theorem regs {x i} (h : BootInterrupt.Incoming x i) :
    let y := ServicePlatformFrontFields.cpu x
    y.r RSP = BootWrapped.stack i ∧ y.r 0 = x.m.cr3 ∧ y.r 3 = BootPair.token i ∧
    y.df = false ∧ (∀ j, j ≠ RSP → j ≠ 0 → j ≠ 3 → y.r j = x.r j) := by
  exact finish h (BootTraceSample.layout h BootSerialAccess.outer.ra)
    (called h).2.1 (called h).2.2

#print axioms saved
#print axioms regs
end FormLang.Architecture.ServicePlatformVoluntaryFrame
