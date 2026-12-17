import FormLang.Architecture.ServiceResidentAdvanceVisit
import FormLang.Architecture.ServiceResidentAdvanceOrder

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

/-- Match the receipt and schedule by occurrence, even when owners repeat. -/
theorem visit {ram origin f nonce st d j ops es xs slots ns rs}
    (s : Refusal.Series ram origin f nonce st d j ops es xs slots ns)
    (h : Agenda es xs (upcoming rs)) {i : Nat} {e} (row : es[i]? = some e) :
    ∃ x a v bank fs t n z c gs tail, xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (upcoming rs)[i]? = some c ∧ es.drop (i+1) = gs ++ tail ∧
      Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z := by
  obtain ⟨x, a, v, bank, fs, t, n, z, hx, ha, hn, receipt, anchor, _⟩ := s.atIndex row
  obtain ⟨y, c, gs, tail, hy, hc, suffix, ticket⟩ := h.atIndex row
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  exact ⟨x, a, v, bank, fs, t, n, z, c, gs, tail, hx, ha, hn, hc, suffix,
    ⟨receipt, anchor, ticket⟩⟩

#print axioms visit

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
