import FormLang.Architecture.ServiceResidentEchoPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows)

/-- Projected input bytes only. The second tape differs at the first owner byte. -/
theorem tapes (c : Core) : ∃ good bad : Status,
    Follows good 0 (Traffic.receive (record c fields)) ∧
    Follows bad 0 (Traffic.receive (record c [.nonce, .number])) ∧ bad 16 ≠ c.bp.toUInt8 := by
  have supply (xs : List UInt8) (b : UInt8) :
      ∃ d : Status, Follows d 0 (Traffic.receive xs) ∧ d xs.length = b := by
    refine ⟨fun k => xs[k]?.getD b, ?_, by simp⟩
    simp only [Follows, Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem
    · rw [ServiceResident.Raw.window_length]
    · intro k hk _
      simp [ServiceResident.Raw.window, List.getElem?_eq_getElem hk]
  obtain ⟨good, hg, _⟩ := supply (record c fields) 0
  obtain ⟨bad, hb, last⟩ := supply (record c [.nonce, .number]) (if c.bp.toUInt8 = 0 then 1 else 0)
  refine ⟨good, bad, hg, hb, ?_⟩
  have len : (record c [.nonce, .number]).length = 16 := by
    simp [record, Field.length, Field.size]
  rw [len] at last
  rw [last]
  split
  · rename_i h
    rw [h]
    decide
  · exact Ne.symm (by assumption)

#print axioms tapes
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
