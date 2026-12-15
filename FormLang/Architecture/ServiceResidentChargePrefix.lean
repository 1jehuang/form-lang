import FormLang.Architecture.ServiceResidentChargeRead
import FormLang.Architecture.ServiceResidentRaw

/-! Replay of projected resident RX through a completed poll boundary. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

private theorem replay (p : Online ram x f h input output bs rs es s y k) (suffix : Bytes) :
    entries h h.start (input ++ suffix) = es ++ entries h s suffix := by
  induction p generalizing suffix with
  | start => rfl
  | next _ step ih =>
    rw [List.append_assoc, ih, List.append_assoc, whole step.valid, List.append_assoc]

theorem append (c : ResidentPoll.Cursor ram x f h status bs es s y k i front) (suffix : Bytes) :
    ledger (Traffic.stream false front ++ suffix) = es ++ entries h s suffix := by
  obtain ⟨input, _, _, p, rx, _⟩ := c.online
  have read : readHeader (h.bytes ++ (input ++ suffix)) = some (h, input ++ suffix) :=
    readHeader_iff.mpr ⟨p.state.2.1, rfl⟩
  rw [rx, List.append_assoc, ledger, read]
  exact replay p suffix

theorem header (c : ResidentPoll.Cursor ram x f h status bs es s y k i front) (suffix : Bytes) :
    ∃ tail, readHeader (Traffic.stream false front ++ suffix) = some (h, tail) := by
  obtain ⟨input, _, _, p, rx, _⟩ := c.online
  exact ⟨input ++ suffix, readHeader_iff.mpr ⟨p.state.2.1, by rw [rx, List.append_assoc]⟩⟩

#print axioms append
#print axioms header
end FormLang.Architecture.ServiceResident.Charge
