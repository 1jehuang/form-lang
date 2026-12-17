import FormLang.Architecture.ServiceResidentRosterJoint

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

theorem Joint.tally {a z log rows} (c : Joint a z log rows) (ps : List Nat) :
    (ps.map (fun p => ((history p log rows).map Entry.charge).sum)).sum +
      ((abandoned a log ps).map (fun j => Sys.KServiceRecovery.price j.q)).sum +
      balance z ps = balance a ps ∧
    epochs a ps + (ps.map (fun p => (history p log rows).length)).sum +
      (abandoned a log ps).length = epochs z ps := by
  induction ps with
  | nil => simp [balance, epochs, abandoned]
  | cons p ps ih =>
    cases hx : a p with
    | none =>
      obtain ⟨hz, hp⟩ := c.absent p hx
      have hs := supplied c.full p
      rw [hp] at hs
      have he : history p log rows = [] := hs.unique .nil
      simpa [balance, epochs, abandoned, hx, hz, he] using ih
    | some x =>
      obtain ⟨y, xs, hy, cert⟩ := c.paid p x hx
      have hf := cert.fuel
      have he := cert.epoch
      simp [balance, epochs, abandoned, hx, hy, List.sum_append] at ih ⊢
      constructor <;> omega

#print axioms Joint.tally
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
