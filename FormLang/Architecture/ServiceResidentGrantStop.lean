import FormLang.Architecture.ServiceResidentRawUnique
import FormLang.Architecture.ServiceResidentRawObserver
import FormLang.Architecture.ServiceResidentGrantPrefix

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)
open ServiceResidentWitnessElf

/-- A stopped RX prefix exhausts the session at the resident projection. -/
theorem whole_rx {input output h bs es u ram x f status limit j ops}
    (s : Session input output h bs es u)
    (r : Raw.Result ram x f status limit j ops .stopped)
    (cut : ∃ more, input = Traffic.stream false ops ++ more) :
    Traffic.stream false ops = input ∧ Traffic.stream true ops = output ∧
    Charge.ledger (Traffic.stream false ops) = es := by
  obtain ⟨parsed, terminal, _⟩ := r.stopped_at
  have scheduled := oracle_iff.mpr ⟨_, _, _, _, s⟩
  obtain ⟨more, eq⟩ := cut
  have empty : more = [] := by
    apply Classical.byContradiction
    intro nonempty
    rw [eq, terminal more nonempty] at scheduled
    contradiction
  rw [empty, List.append_nil] at eq
  rw [← eq] at parsed ⊢
  exact ⟨rfl, Option.some.inj (parsed.symm.trans scheduled), issued s⟩

#print axioms whole_rx
end FormLang.Architecture.ServiceResident.Grant
