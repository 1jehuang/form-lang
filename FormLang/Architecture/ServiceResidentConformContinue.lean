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

theorem move {ram x h f st d irq p rows k m r}
    (leg : Turn ram x h f st d irq p rows k m (.next r)) {u input output bs es w limit}
    (port : AtPort p u) (spec : Dialogue h u input output bs es w)
    (le : r.io.rx ≤ limit) (same : Agrees d p.io.rx limit input) :
    ∃ (b : Batch), ∃ next sent tail later,
      input = b.bytes ++ (play u b).acks h.nonce ++ next ∧
      output = (play u b).bytes h.nonce ++ sent ∧ bs = b :: tail ∧
      es = (play u b).entries ++ later ∧ Dialogue h (play u b).after next sent tail later w ∧
      Moved h p r rows u b d limit next := by
  cases leg with
  | served admit run last =>
    cases last with
    | @drained i cpu io bank _ _ =>
      obtain ⟨rx, chunk⟩ := received admit run.loaded
      obtain ⟨idx, ct, cur⟩ := advance run port.index port.count rfl
      rw [rx] at cur
      change io.rx ≤ limit at le
      rw [cur] at le
      obtain ⟨next, sent, tail, later, hin, hout, hb, he, rest⟩ :=
        unpack run.loaded.input.1 chunk (Nat.le_trans (Nat.le_add_right _ _) le) spec same
      refine ⟨_, next, sent, tail, later, hin, hout, hb, he, rest,
        entire run port.index rfl, ⟨idx, ct⟩, cur, ?_⟩
      rw [hin, List.append_assoc] at same
      change Agrees d io.rx limit next
      rw [cur]
      exact same.drop.drop

#print axioms move

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
