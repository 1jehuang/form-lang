import FormLang.Architecture.ServiceResidentRosterGate
import FormLang.Architecture.ServiceResidentRosterSeats

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

theorem Checked.visit {b a z h m n u i p} (c : Checked b a z h m n u) (seat : (i,p) ∈ b.seats) :
    ∃ x y, a p = some x ∧ z p = some y ∧ (b.visit i).run x = some y := by
  obtain ⟨x,ha,hm⟩ := c.present i p seat
  refine ⟨x,view n i,ha,?_,Visit.run_iff.mpr ⟨h,m,u,n,c.start,hm,c.paid,rfl⟩⟩
  rw [c.result,Boot.update,c.index_iff.mpr seat]
  exact domain c.paid i ⟨x,hm⟩

/-- Every step either leaves the principal alone or advances exactly
one checked restart part, including reservations on abandoned paths. -/
theorem project_step {a z e} (ok : step a e = some z) (p : Nat) :
    (pick p e = none ∧ z p = a p) ∨
      ∃ part x y, pick p e = some part ∧ a p = some x ∧ z p = some y ∧
        advance p x part = some y := by
  cases e with
  | boot b =>
    obtain ⟨_,_,_,_,c⟩ := apply_iff.mp ok
    cases idx : b.index p with
    | none => exact Or.inl (by simp [pick,idx,c.result,Boot.update])
    | some i =>
      obtain ⟨x,y,hx,hy,v⟩ := c.visit (c.index_iff.mp idx)
      exact Or.inr ⟨.boot (b.visit i),x,y,by simp [pick,idx],hx,hy,v⟩
  | gap q g =>
    obtain ⟨x,hx,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,hy,last⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj last
    by_cases eq : p = q
    · subst q
      exact Or.inr ⟨.gap g,x,y,by simp [pick],hx,by simp,hy⟩
    · exact Or.inl (by simp [pick,eq])

/-- Projection preserves absence, including for an empty roster. Existing
accounts receive their exact serialized replay with slot changes intact. -/
theorem projection {a z log} (ok : run a log = some z) (p : Nat) :
    (a p = none → z p = none ∧ parts p log = []) ∧
    (∀ x, a p = some x → ∃ y, z p = some y ∧ replay p x (parts p log) = some y) := by
  induction log generalizing a with
  | nil =>
    cases Option.some.inj ok
    exact ⟨fun e => ⟨e,rfl⟩, fun x e => ⟨x,e,rfl⟩⟩
  | cons e log ih =>
    obtain ⟨t,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨absent,known⟩ := ih more
    rcases project_step one p with ⟨skip,same⟩ | ⟨part,x,y,hit,hx,hy,paid⟩
    · have off : parts p (e :: log) = parts p log := by simp [parts,skip]
      rw [off,← same]
      exact ⟨absent,known⟩
    · have on : parts p (e :: log) = part :: parts p log := by simp [parts,hit]
      obtain ⟨w,hw,rest⟩ := known y hy
      rw [on,hx]
      refine ⟨by simp, ?_⟩
      intro _ eq
      cases Option.some.inj eq
      exact ⟨w,hw,Option.bind_eq_some_iff.mpr ⟨y,paid,rest⟩⟩

#print axioms Checked.visit
#print axioms project_step
#print axioms projection

end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
