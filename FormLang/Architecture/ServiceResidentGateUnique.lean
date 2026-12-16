import FormLang.Architecture.ServiceResidentGateNative

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

private theorem retDet {P pc x e y z k l}
    (a : XSteps P pc x e y k) (b : XSteps P pc x e z l)
    (stop : fetchX P e = some .ret) : y = z ∧ k = l := by
  induction a generalizing l with
  | refl =>
    cases b with
    | refl => exact ⟨rfl, rfl⟩
    | step f h _ => cases Option.some.inj (f.symm.trans stop); cases h
  | step f h _ ih =>
    cases b with
    | refl => cases Option.some.inj (f.symm.trans stop); cases h
    | step g j tail =>
      cases Option.some.inj (f.symm.trans g)
      cases Option.some.inj (h.symm.trans j)
      obtain ⟨eq, ticks⟩ := ih tail stop
      exact ⟨eq, congrArg Nat.succ ticks⟩

/-- In the resident projection the same entry state determines the pick,
    even when the two witnesses use different mask parameters. -/
theorem unique {x y z m n c d} (a : Scheduler.Pick x y m c) (b : Scheduler.Pick x z n d) :
    y = z ∧ c.owner = d.owner ∧ c.probes = d.probes := by
  obtain ⟨_, p, _, o, rfl⟩ := a.call
  obtain ⟨_, q, _, u, rfl⟩ := b.call
  obtain ⟨_, _, r, _, rfl⟩ := p.path
  obtain ⟨_, _, s, _, rfl⟩ := q.path
  obtain ⟨rfl, ticks⟩ := retDet r.run s.run r.ret
  exact ⟨rfl, o.symm.trans u, by omega⟩

#print axioms unique
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
