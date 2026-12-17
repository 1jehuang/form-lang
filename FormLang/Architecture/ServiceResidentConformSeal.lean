import FormLang.Architecture.ServiceResidentConformAlign

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)

/-- Identify the supplied header from received bytes, not the sending principal. -/
theorem opening {ram x ie st d irq q v h b s j y}
    (a : Source ram x ie st d irq q v h b s j y) {g : Header} {input output bs es w limit}
    (spec : Sys.KResident.Session input output g bs es w) (le : v.rx ≤ limit)
    (same : Agrees d 0 limit input) :
    g = h ∧ v.rx = h.bytes.length + b.bytes.length ∧ ∃ rest sent,
      input = h.bytes ++ rest ∧ output = h.ready ++ sent ∧
      Dialogue h h.start rest sent bs es w ∧ Agrees d h.bytes.length limit rest ∧
      Chunk d h.bytes.length b.bytes := by
  have len := congrArg List.length a.input
  rw [ServiceResident.Raw.window_length, List.length_append] at len
  have chunk : Chunk d 0 (h.bytes ++ b.bytes) := by
    unfold Chunk
    rw [List.length_append, ← len, a.input]
  cases spec with
  | @run _ rest sent _ _ _ valid trace =>
    obtain ⟨xs, ys, eq⟩ := common same chunk (by rw [Nat.zero_add, List.length_append, ← len]; exact le)
    rw [List.append_assoc, List.append_assoc] at eq
    have parsed : readHeader (h.bytes ++ (b.bytes ++ xs)) = some (h, b.bytes ++ xs) :=
      readHeader_iff.mpr ⟨a.valid, rfl⟩
    have other : readHeader (h.bytes ++ (b.bytes ++ xs)) = some (g, rest ++ ys) :=
      readHeader_iff.mpr ⟨valid, eq⟩
    have iden : g = h := congrArg Prod.fst (Option.some.inj (other.symm.trans parsed))
    subst g
    refine ⟨rfl, len, rest, sent, rfl, rfl, trace, by simpa using same.drop, ?_⟩
    have win := a.input
    rw [len] at win
    have split : ServiceResident.Raw.window d 0 (h.bytes.length + b.bytes.length) =
        ServiceResident.Raw.window d 0 h.bytes.length ++
        ServiceResident.Raw.window d h.bytes.length b.bytes.length := by
      simp only [ServiceResident.Raw.window, List.range_add, List.map_append, List.map_map,
        Function.comp_def, Nat.zero_add]
    rw [split] at win
    have tail := congrArg (List.drop h.bytes.length) win
    simpa [Chunk, List.drop_append, ServiceResident.Raw.window_length] using tail

#print axioms opening
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
