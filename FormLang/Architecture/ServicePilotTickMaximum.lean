import FormLang.Architecture.ServicePilotTickWindow
import FormLang.Architecture.ServicePilotTickEquality

/-! Extremes of logical interrupt scheduling, not PIT timing or sharpness of the work bound. -/
namespace FormLang.Architecture.ServicePilotTickMaximum
open Backend.X64 (XSt XSteps)
open BootByteWalk (Bytes)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotBootWindow (Prefix offered inputsOf port)
open ServicePilotTickEquality (quiet quiet_iff unique)
open ServicePilotTickHistory (Chain Plans)
open ServicePilotTickSwitch (Tick)
open ServicePilotMailExamples (allSix embedded_calls allSix_calls)

def tick (scratch : Sys.X86Trap.St) : Tick := ⟨fun j => j == 0, rfl, scratch⟩

/-- Both deliveries occur at pending RET, with no guest step between them. -/
def full (f : Schedule) : Plans := fun i m =>
  .twice (tick (f i).scratch) (tick (f i).scratch) m 0 (by omega)

theorem dispatches {ram f i x qs rs y n d} (h : Chain ram f (full f) i x qs rs y n d) :
    d = 2 * qs.length := by
  induction h with
  | nil => rfl
  | @cons i x q y n d qs rs z m e head _ ih =>
    obtain ⟨_,_,_,_,_,_,_,count⟩ := head.witness
    change d = 2 at count
    rw [List.length_cons, count, ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]

theorem twenty (ram : Bytes) (x : XSt) (f : Schedule) :
    ∃ w mid y n, ServicePilotTickWindow.Run ram x f (full f) (offered allSix) w mid y n 20 ∧ counter y = 10 := by
  obtain ⟨w,mid,y,n,d,h⟩ := ServicePilotTickWindow.run ram x f (full f) (offered allSix)
  have six : (ServicePilotMailbox.calls port (offered allSix)).length = 6 := allSix_calls
  have count := dispatches h.history
  rw [inputsOf, List.length_append, embedded_calls, six] at count
  subst d
  exact ⟨w,mid,y,n,h,by rw [h.count, six]⟩

/-- Lift the prefix itself, retaining both machines at the serial boundary and end. -/
theorem quiet_run {ram x f es w mid y k l} (p : Prefix ram x f es w mid y k l) :
    ServicePilotTickWindow.Run ram x f quiet es w mid y (k+l) 0 := by
  have ready := ServicePilotTickReady.boot p.reset p.initial
  have first := (quiet_iff (d := 0) ready).mpr ⟨p.first,rfl⟩
  have next := (first.result ready (by rw [p.initial.zero]; decide)).2.1
  exact ⟨p.reset,p.initial,⟨k,0,first,l,0,(quiet_iff next).mpr ⟨p.second,rfl⟩,rfl,rfl⟩,
    (quiet_iff ready).mpr ⟨p.history,rfl⟩,p.guard,p.clean,p.count,p.limit,p.guest,
    Nat.zero_le _, Nat.le_trans p.work (by decide)⟩

private theorem steps_same {prog pc x q y z n} (a : XSteps prog pc x q y n)
    (b : XSteps prog pc x q z n) : y = z := by
  induction a with
  | refl => cases b; rfl
  | step fetch next _ ih =>
    cases b with
    | step fetch' next' rest =>
      cases Option.some.inj (fetch.symm.trans fetch')
      cases Option.some.inj (next.symm.trans next')
      exact ih rest

/-- Even independently supplied quiet runs must agree from the reset onward. -/
theorem quiet_same {ram x f es w mid y k l w' mid' y' n d}
    (p : Prefix ram x f es w mid y k l)
    (r : ServicePilotTickWindow.Run ram x f quiet es w' mid' y' n d) :
    w = w' ∧ mid = mid' ∧ y = y' ∧ n = k+l ∧ d = 0 := by
  have eq := steps_same p.reset.steps r.reset.steps
  subst w'
  have h := quiet_run p
  obtain ⟨_,_,a,_⟩ := h.first
  obtain ⟨_,_,b,_⟩ := r.first
  obtain ⟨_,hy,hn,hd⟩ := unique h.history r.history
  exact ⟨rfl,(unique a b).2.1,hy,hn.symm,hd.symm⟩

#print axioms dispatches
#print axioms twenty
#print axioms quiet_run
#print axioms quiet_same
end FormLang.Architecture.ServicePilotTickMaximum
