import FormLang.Architecture.ServiceResidentRefusalLive

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem tapes (c : Echo.Core) (d : Status) (r : Nat) : ∃ good bad : Status,
    (∀ q, q < r → good q = d q ∧ bad q = d q) ∧
    ServiceResident.Raw.Follows good r (Traffic.receive (Echo.record c Echo.fields)) ∧
    ServiceResident.Raw.Follows bad r (Traffic.receive (Echo.record c [.nonce,.number])) ∧
    bad (r+16) ≠ c.bp.toUInt8 := by
  obtain ⟨g,b,hg,hb,wrong⟩ := Echo.tapes c
  let shift (t : Status) : Status := fun q => if q < r then d q else t (q-r)
  have atOffset (t : Status) (k : Nat) : shift t (r+k) = t k := by
    simp [shift, Nat.not_lt.mpr (Nat.le_add_right r k)]
  have window (t : Status) (n : Nat) :
      ServiceResident.Raw.window (shift t) r n = ServiceResident.Raw.window t 0 n := by
    simp only [ServiceResident.Raw.window, atOffset, Nat.zero_add]
  refine ⟨shift g, shift b, fun q h => by simp [shift, h], ?_, ?_, ?_⟩
  · rw [ServiceResident.Raw.Follows, window]
    exact hg
  · rw [ServiceResident.Raw.Follows, window]
    exact hb
  · rw [atOffset]
    exact wrong

#print axioms tapes
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
