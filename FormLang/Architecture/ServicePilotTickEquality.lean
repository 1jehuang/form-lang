import FormLang.Architecture.ServicePilotTickDet
import FormLang.Architecture.ServicePilotTickHistory

namespace FormLang.Architecture.ServicePilotTickEquality
open ServicePilotTickHistory (Chain Plans)
open ServicePilotTickReady (Ready)
open ServicePilotHistory (History)

/-- Fixed plans determine every observed reply, the final machine and both costs. -/
theorem unique {ram f plans i x qs rs ts y z k d l e}
    (h : Chain ram f plans i x qs rs y k d) (t : Chain ram f plans i x qs ts z l e) :
    rs = ts ∧ y = z ∧ k = l ∧ d = e := by
  induction h generalizing ts z l e with
  | nil => cases t; exact ⟨rfl,rfl,rfl,rfl⟩
  | cons head _ ih =>
    cases t with
    | cons next tail =>
      obtain ⟨rfl,rfl,rfl⟩ := ServicePilotTickDet.unique head next
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl,rfl⟩

def quiet : Plans := fun _ _ => .quiet

/-- With no switches, the raw machines and guest costs are exactly those of
uninterrupted history, including the empty history. -/
theorem quiet_iff {ram f i x qs rs y k d} (r : Ready ram x) :
    Chain ram f quiet i x qs rs y k d ↔ History ram f i x qs rs y k ∧ d = 0 := by
  constructor
  · intro h
    clear r
    induction h with
    | nil => exact ⟨.nil _ _,rfl⟩
    | @cons i x q y n d qs rs z m e head _ ih =>
      obtain ⟨next,u,v,out,b,c,path,count⟩ := head.witness
      change y = next at path
      change d = 0 at count
      subst next
      obtain ⟨tail,rfl⟩ := ih
      exact ⟨.cons ⟨u,v,out,b,c.execution,c.rawState,c.cost⟩ tail,count⟩
  · rintro ⟨h,rfl⟩
    induction h with
    | nil => exact .nil _ _
    | @cons i x q y n qs rs z m round _ ih =>
      obtain ⟨u,v,out,a,w⟩ := ServicePilotOneLoad.witnessed r.text r.live round
      have c : ServicePilotInvokeSafety.SafeCall ram (f i) x q y n u v out a :=
        ⟨w,ServicePilotInvokeStack.call w.execution,
          ServicePilotInvokeSafety.boundary w.execution w.decoded⟩
      exact Chain.cons (plans := quiet) (i := i) (d := 0) (y := y)
        ⟨r,y,u,v,out,a,c,rfl,rfl⟩ (ih (r.normal c).1)

#print axioms unique
#print axioms quiet_iff
end FormLang.Architecture.ServicePilotTickEquality
