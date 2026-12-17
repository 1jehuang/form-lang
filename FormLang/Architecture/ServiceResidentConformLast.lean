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

theorem final_turn {ram x h f st d irq p rows k m dst}
    (leg : Turn ram x h f st d irq p rows k m dst) (_endAt : Final dst)
    {u input output bs es w} (port : AtPort p u)
    (spec : Dialogue h u input output bs es w)
    (same : Agrees d p.io.rx (rx dst) input) :
    Aligned h p input output es (rows.map Row.entry) dst := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases leg with
    | served a r last =>
      obtain ⟨cursor, chunk⟩ := received a r.loaded
      have bound := Nat.le_trans (chain_rx r.path) (Nat.le_of_eq (arrives last))
      obtain ⟨_, _, _, later, _, _, _, entries, _⟩ :=
        unpack r.loaded.input.1 chunk (Nat.le_trans (Nat.le_of_eq cursor.symm) bound) spec same
      obtain ⟨fs, part⟩ := portion r port.index
      exact ⟨fs ++ later.map Entry.frame, by rw [entries, List.map_append, part, List.append_assoc]⟩
    | _ => exact ⟨_, rfl⟩
  · intro t z e
    obtain ⟨empty, _, cursor, _⟩ := leg.success e
    obtain ⟨bytes, entries, _⟩ := stopped leg e spec same
    rw [empty, entries, bytes, e]
    exact ⟨rfl, cursor⟩
  · intro t z e _
    have sent := (leg.success e).2.1
    obtain ⟨_, _, nil⟩ := stopped leg e spec same
    subst bs
    cases spec
    rw [← port.count]
    exact sent

#print axioms final_turn

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
