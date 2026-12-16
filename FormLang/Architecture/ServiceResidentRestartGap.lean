import FormLang.Architecture.ServiceResidentRestartDefs

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

def Lost.action (g : Lost) (p : Nat) (a : Snapshot) : Record :=
  match Rate.reserve a ⟨p,g.packet⟩ g.atTime with
  | (none,_) => .reject ⟨p,g.packet⟩ g.atTime
  | (some j,_) => if same g.db a then .reopen g.db else .paid j g.atTime g.settled

theorem Lost.allowed (g : Lost) (p : Nat) (a z : Snapshot) :
    g.run p a = some z ↔ z = g.db ∧
      (z = (Rate.reserve a ⟨p,g.packet⟩ g.atTime).2 ∨ g.settled = false ∧ z = a) := by
  simp only [run]
  split <;> rename_i h <;> simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', same_iff] at h
  · constructor
    · intro e; cases Option.some.inj e; exact ⟨rfl, h⟩
    · exact fun e => congrArg some e.1.symm
  · constructor
    · intro e; cases e
    · rintro ⟨rfl, ok⟩; exact (h ok).elim

private theorem paidWithIssued {p a j t z} (h : Rate.Step p a (.paid j t true) z) (b : Bool) :
    Rate.Step p a (.paid j t b) z := by
  cases h with
  | paid _ ok _ => exact .paid _ ok b

theorem Lost.step {g : Lost} {p a z} (ok : g.run p a = some z) :
    Rate.Step p a (g.action p a) z := by
  obtain ⟨rfl, endpoints⟩ := (g.allowed p a z).mp ok
  have h := Rate.submit a ⟨p,g.packet⟩ g.atTime
  unfold action
  split
  · rename_i u e
    have no := congrArg Prod.fst e
    have unchanged := Rate.rejected_unchanged no
    rw [unchanged] at endpoints
    rw [endpoints.elim id And.right]
    exact .reject no
  · rename_i j u e
    split
    · rename_i old
      exact .reopen p (.inl ((same_iff _ _).mp old))
    · rename_i changed
      have next := endpoints.resolve_right (fun old => changed ((same_iff _ _).mpr old.2))
      rw [next]
      simp only [e] at h ⊢
      exact paidWithIssued h _

#print axioms Lost.allowed
#print axioms Lost.step

end FormLang.Architecture.ServiceResident.Grant.Restart
