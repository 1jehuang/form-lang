import FormLang.Architecture.ServiceResidentRosterGate
import FormLang.Architecture.ServiceResidentRosterSeats

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

private theorem pairs_ext {α β : Type} {xs ys : List (α × β)}
    (keys : xs.map Prod.fst = ys.map Prod.fst)
    (unique : ∀ i p q, (i,p) ∈ xs → (i,q) ∈ ys → p = q) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using keys.symm
  | cons x xs ih =>
    obtain ⟨i,p⟩ := x
    cases ys with
    | nil => simp at keys
    | cons y ys =>
      obtain ⟨j,q⟩ := y
      simp only [List.map_cons, List.cons.injEq] at keys
      obtain ⟨rfl, tail⟩ := keys
      have eq := unique i p q (by simp) (by simp)
      subst q
      exact congrArg (List.cons (i,p)) (ih tail fun k r s l h =>
        unique k r s (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ h))

#print axioms pairs_ext

theorem distinguish {b d : Boot} {a z t : Directory}
    (left : b.apply? a = some z) (right : d.apply? a = some t)
    (header : b.header = d.header) (initial : b.initial = d.initial)
    (apart : ∀ p q x, a p = some x → a q = some x → p = q) : b.seats = d.seats := by
  obtain ⟨h,m,n,u,c⟩ := apply_iff.mp left
  obtain ⟨k,r,s,v,e⟩ := apply_iff.mp right
  have start := c.start
  rw [header, initial, e.start] at start
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj start)
  refine pairs_ext (c.slots.trans e.slots.symm) ?_
  intro i p q l g
  obtain ⟨x,hp,hx⟩ := c.present i p l
  obtain ⟨y,hq,hy⟩ := e.present i q g
  exact apart p q x hp (hq.trans (hy.symm.trans hx))

#print axioms distinguish
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
