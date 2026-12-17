import FormLang.Architecture.ServiceResidentRosterDefs

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

theorem read_iff {seats count raw b} (i : Nat) :
    read? seats count raw = some b ↔ b.seats = seats ∧ visit? i count raw = some (b.visit i) := by
  cases b
  simp only [read?, visit?, Boot.visit, bind, pure, Option.bind_eq_some_iff, Prod.exists,
    Option.some.injEq, Boot.mk.injEq, Visit.mk.injEq, true_and]
  constructor
  · rintro ⟨_, ⟨h,p,hp,a,q,aq,t,ht,rfl⟩, rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,h,p,hp,a,q,aq,t,ht,rfl,rfl,rfl⟩
  · rintro ⟨rfl,h,p,hp,a,q,aq,t,ht,rfl,rfl,rfl⟩
    exact ⟨_,⟨h,p,hp,a,q,aq,t,ht,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem read_wire {seats count raw b i x y} (r : read? seats count raw = some b)
    (ok : (b.visit i).run x = some y) : count = b.turns.length ∧
    raw = Stream.frame b.header ++ Stream.frame b.initial ++ b.turns.flatMap Exchange.wire := by
  exact ((visit_iff ok i count raw).mp ((read_iff i).mp r).2).2

#print axioms read_iff
#print axioms read_wire
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
