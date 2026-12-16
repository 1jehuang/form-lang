import FormLang.Architecture.ServiceResidentEnrollFlow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResident.Raw

/-- A fragment prices every walk up to and including its first failed
poll. Only the successful arm can reach a following fragment. -/
def Segment (x : XSt) (p : Prime.S) (c : Core) (pc : Nat) (ops : List Traffic.Op)
    (k target : Nat) (post : Core → Prop) : Prop :=
  ∀ ⦃st d i j ok ys⦄, Traffic.Walk st i ops j ok ys → Follows d c.rx ys →
    if ok then ∃ v, Flow st d c pc i v target j ys k ∧ post v
    else Failed x p st d c pc i j ys k

variable {x : XSt} {p : Prime.S} {c v : Core} {pc a b k m : Nat}
  {ops more : List Traffic.Op} {P Q : Core → Prop}

theorem Segment.map (f : Segment x p c pc ops k a P) (g : ∀ u, P u → Q u) :
    Segment x p c pc ops k a Q := by
  intro st d i j ok ys w src
  have r := f w src
  cases ok with
  | false => exact r
  | true =>
    obtain ⟨u,path,post⟩ := r
    exact ⟨u,path,g u post⟩

theorem Segment.then (f : Segment x p c pc ops k a P)
    (g : ∀ u, P u → Segment x p u a more m b Q) :
    Segment x p c pc (ops ++ more) (k+m) b Q := by
  intro st d i j ok ys w src
  rcases partition w with ⟨rfl,stop⟩ | ⟨l,zs,h,r,rfl⟩
  · exact Failed.raise (f stop src) (Nat.le_add_right _ _)
  obtain ⟨front,rest⟩ := split_input src
  obtain ⟨u,path,post⟩ := f h front
  rw [← path.read] at rest
  have last := g u post r rest
  cases ok with
  | false => exact Failed.pre last path
  | true =>
    obtain ⟨y,q,done⟩ := last
    exact ⟨y,path.then q,done⟩

theorem Segment.hop (path : ∀ st d i, Path st d k c pc i v a i) (read : v.rx = c.rx)
    (sent : v.sent = c.sent) (last : P v) : Segment x p c pc [] k a P := by
  intro st d i j ok ys w _
  cases w
  exact ⟨v,Flow.hop (path _ _ _) read sent,last⟩

theorem Segment.pre (f : Segment x p v a ops k b P)
    (path : ∀ st d i, Path st d m c pc i v a i) (read : v.rx = c.rx)
    (sent : v.sent = c.sent) : Segment x p c pc ops (m+k) b P := by
  refine Segment.then (ops := []) (more := ops) (a := a) (k := m) (P := fun y => y = v) ?_ ?_
  · exact Segment.hop (P := fun y => y = v) path read sent rfl
  · intro u hu
    subst u
    exact f

theorem Segment.post (f : Segment x p c pc ops k a P)
    (g : ∀ u, P u → ∃ y, (∀ st d i, Path st d m u a i y b i) ∧
      y.rx = u.rx ∧ y.sent = u.sent ∧ Q y) :
    Segment x p c pc ops (k+m) b Q := by
  rw [← List.append_nil ops]
  apply f.then
  intro u hu
  obtain ⟨y,path,read,sent,q⟩ := g u hu
  exact Segment.hop path read sent q

#print axioms Segment.then
#print axioms Segment.post

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
