import FormLang.Architecture.ServiceResidentChargeRead
import FormLang.Sys.KResidentOffer

/-! Resident RX projection only. No delivery or authentication is inferred. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident

private theorem dialogue {h state input output bs es u}
    (d : Dialogue h state input output bs es u) : Charge.entries h state input = es := by
  induction d with
  | stop => exact Charge.empty rfl
  | turn ok _ ih => rw [List.append_assoc, Charge.whole ok, ih]

theorem issued {input output h bs es u} (s : Session input output h bs es u) :
    Charge.ledger input = es := by
  cases s with
  | run valid trace =>
    rw [Charge.ledger, readHeader_iff.mpr ⟨valid, rfl⟩]
    exact dialogue trace

theorem «prefix» {rx input output h bs es u} (s : Session input output h bs es u)
    (cut : ∃ tail, input = rx ++ tail) : ∃ rest, es = Charge.ledger rx ++ rest := by
  obtain ⟨tail, rfl⟩ := cut
  rw [← issued s]
  exact Charge.grows rx tail

#print axioms issued
#print axioms Grant.prefix
end FormLang.Architecture.ServiceResident.Grant
