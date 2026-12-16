import FormLang.Architecture.ServiceResidentGrantPrefix
import FormLang.Sys.KServiceRecovery

/-! Header recovery on the resident RX projection only. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

theorem recognized {input output h bs es u rx h2 tail} (s : Session input output h bs es u)
    (cut : ∃ back, input = rx ++ back) (read : readHeader rx = some (h2, tail)) : h2 = h := by
  obtain ⟨back, eq⟩ := cut
  obtain ⟨ok, bytes⟩ := readHeader_iff.mp read
  have extended : readHeader input = some (h2, tail ++ back) :=
    readHeader_iff.mpr ⟨ok, by rw [eq, bytes, List.append_assoc]⟩
  cases s with
  | run valid _ =>
    rw [readHeader_iff.mpr ⟨valid, rfl⟩] at extended
    exact (congrArg Prod.fst (Option.some.inj extended)).symm

theorem short {input output h bs es u rx} (s : Session input output h bs es u)
    (cut : ∃ back, input = rx ++ back) (read : readHeader rx = none) :
    Charge.ledger rx = [] ∧ rx.length < h.bytes.length := by
  refine ⟨by rw [Charge.ledger, read], ?_⟩
  obtain ⟨back, eq⟩ := cut
  cases s with
  | run valid _ =>
    apply Nat.lt_of_not_ge
    intro full
    have front := congrArg (List.take h.bytes.length) eq
    rw [List.take_left, List.take_append_of_le_length full] at front
    have bytes : rx = h.bytes ++ rx.drop h.bytes.length := by
      exact (List.take_append_drop h.bytes.length rx).symm.trans (by rw [← front])
    rw [readHeader_iff.mpr ⟨valid, bytes⟩] at read
    contradiction

#print axioms recognized
#print axioms short
end FormLang.Architecture.ServiceResident.Grant
