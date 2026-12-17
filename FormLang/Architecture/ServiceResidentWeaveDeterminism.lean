import FormLang.Architecture.ServiceResidentBurst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotTickSwitch (Tick Switch)

private theorem sameRun {p : List XInstr} {i j : Int} {x y z : XSt} {n : Nat}
    (a : XSteps p i x j y n) (b : XSteps p i x j z n) : y = z := by
  induction a with
  | refl => cases b; rfl
  | step f g _ ih =>
    cases b with
    | step f' g' tail =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (g.symm.trans g')
      exact ih tail

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {u v : St}
  {x y : XSt} {pc left : Nat} {tick : Tick}

/-- A fixed resident timer switch determines both live projections. -/
theorem identical {y' : XSt} {v' : St} (sw : Switch ram s tick u pc x left y v)
    (sw' : Switch ram s tick u pc x left y' v') : y = y' ∧ v = v' := by
  obtain ⟨h,d,t,r,l,a,rfl⟩ := sw.path
  obtain ⟨h',d',t',r',l',a',rfl⟩ := sw'.path
  have hh := r.charged.classified.trans r'.charged.classified.symm
  subst h'
  have hd := sameRun r.dispatch.path r'.dispatch.path
  subst d'
  have ht : t = t' := (Prod.mk.inj (Option.some.inj (l.path.symm.trans l'.path))).1
  have hv := Option.some.inj (a.execute.symm.trans a'.execute)
  subst t' v'
  exact ⟨rfl, rfl⟩

#print axioms identical
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
