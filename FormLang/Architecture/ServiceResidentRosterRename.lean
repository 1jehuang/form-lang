import FormLang.Architecture.ServiceResidentRosterEquiv
import FormLang.Architecture.ServiceResidentRosterGate

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

theorem rename {b : Boot} {a z : Directory} (ok : b.apply? a = some z)
    {f : Nat → Nat} (inj : ∀ x y, f x = f y → x = y) (same : ∀ p, a (f p) = a p) :
    ∃ t, (b.rename f).apply? a = some t ∧ ∀ p, t (f p) = z p := by
  obtain ⟨h,m,n,u,c⟩ := apply_iff.mp ok
  refine ⟨(b.rename f).update a n, apply_iff.mpr ⟨h,m,n,u,c.start,?_,?_,?_,c.paid,rfl⟩,?_⟩
  · simp only [Boot.rename, List.map_map]
    exact c.slots
  · have dis : ((b.seats.map Prod.snd).map f).Nodup :=
      c.distinct.map f (fun x y ne eq => ne (inj x y eq))
    simp only [Boot.rename, List.map_map] at dis ⊢
    exact dis
  · intro i q mem
    obtain ⟨⟨j,p⟩,src,eq⟩ := List.mem_map.mp mem
    change (j, f p) = (i, q) at eq
    cases eq
    rw [same]
    exact c.present i p src
  · intro p
    rw [c.result]
    simp only [Boot.update, b.renamed_index inj, same]

#print axioms rename
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
