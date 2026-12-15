import FormLang.Architecture.ServicePlatformRoute

namespace FormLang.Architecture.ServicePlatformSettleSurvive
open Backend.X64 BootSerialReturn

variable {r : Nat} (hr : r ∈ [5,8,9,12])
include hr

private theorem away : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ RSP ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 := by
  simp [RSP] at hr ⊢
  omega

private theorem push (x : XSt) (q : Nat) : (exec1 (.push q) x).r r = x.r r := by
  have h : (exec1 (.push q) x).r = (x.set RSP (x.r RSP - 8)).r := by
    simp only [exec1, x86, X86.step, XSt.r]; split <;> rfl
  rw [h, set_r, ite_eq_right (away hr).2.2.2.2.1]

private theorem call (x : XSt) (ra : Nat) : (BootCallSite.call x ra).r r = x.r r := by
  simp only [BootCallSite.call, set_r, ite_eq_right (away hr).1, push hr]

private theorem save (qs : List Nat) (x : XSt) : (execL (qs.map .push) x).r r = x.r r := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih => exact (ih (exec1 (.push q) x)).trans (push hr x q)

private theorem row (i : Bool) (x : XSt) : (ServicePlatformRoute.row i x).x.r r = x.r r := by
  obtain ⟨a,_,_,d,_,f,_,_⟩ := away hr
  simp only [ServicePlatformRoute.row, ServicePlatformFrontRax.set,
    show ∀ s, (ServicePlatformRouteFlags.flags s false false).x.r r = s.x.r r from fun _ => rfl,
    ServicePlatformExitReport.sourceAt, BootSerialReturn.start, BootSerialAccess.caller, BootInterrupt.save,
    set_r, ite_eq_right a, ite_eq_right d, ite_eq_right f, call hr, save hr]
  rfl

private theorem serial {lsr c s t n} (p : BootSerialReturn.Run lsr c s t n) : t.x.r r = s.x.r r := by
  obtain ⟨a,b,d,_,e,_,g,_⟩ := away hr
  induction p with
  | refl => rfl
  | @step s t op len n _ _ ih =>
    rw [ih]
    cases op <;> simp only [BootSerialReturn.exec, setAl, call hr,
      show exec1 .ret s.x = s.x.set RSP (s.x.r RSP + 8) from rfl,
      set_r, ite_eq_right a, ite_eq_right b, ite_eq_right d, ite_eq_right e, ite_eq_right g]
    all_goals simp [XSt.r, XSt.set, X86.upd, a]

private theorem load (x : XSt) : (exec1 (.ld 7 14) x).r r = x.r r := by
  have h := (away hr).2.2.2.2.2.2.1
  simp only [exec1, x86, X86.step, XSt.r]
  split <;> simp [X86.upd, h]

private theorem arguments (x : XSt) : (BootExitToReset.arguments x).r r = x.r r := by
  obtain ⟨_,_,_,_,e,f,g,h⟩ := away hr
  unfold BootExitToReset.arguments
  dsimp only
  change ((((_ : XSt).set 14 _).set 7 _).set 6 1024).r r = _
  simp only [set_r, ite_eq_right e, ite_eq_right f, ite_eq_right g, ite_eq_right h, load hr]

private theorem entry (t : S) : (ServicePlatformExitReport.entry t).r r = t.x.r r := by
  obtain ⟨_,_,d,_,_,f,g,_⟩ := away hr
  simp only [ServicePlatformExitReport.entry, BootExitToReset.setup, call hr, arguments hr,
    BootInterrupt.classify, set_r, ite_eq_right d, ite_eq_right f, ite_eq_right g]
  unfold BootInterrupt.charge
  split <;> rfl

omit hr in
theorem regs {lsr m x t n i} (p : ServicePlatformRoute.Routed lsr m x t n i)
    (r : Nat) (hr : r ∈ [5,8,9,12]) : (ServicePlatformExitReport.entry t).r r = x.r r :=
  (entry hr t).trans ((serial hr p.run).trans (row hr i x))

#print axioms regs
end FormLang.Architecture.ServicePlatformSettleSurvive
