import FormLang.Architecture.ServiceResidentCustodySession

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)
/-- The first CALL and later NEXTs share a single RX cursor. A refusal
freezes it; it cannot erase the already published row. -/
theorem layout {ram x ie st d irq q v h b s j y f rows out xs dst input output bs es w}
    (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (spec : Session input output h bs es w) (same : Conform.Agrees d 0 (Conform.rx dst) input) :
    ∃ rest, input = h.bytes ++ rest ∧ Positions h h.start h.bytes.length (Conform.rx dst)
      rest es (Fence.published rows xs) := by
  have bound := Conform.first_rx r
  obtain ⟨_,len,rest,sent,rfl,rfl,dialogue,agree,chunk⟩ := Conform.opening r.src spec bound same
  obtain ⟨next,reply,tail,later,rfl,rfl,rfl,rfl,trace⟩ :=
    Conform.unpack r.src.opening.valid chunk (len ▸ bound) dialogue agree
  refine ⟨_,rfl,?_⟩
  have here := within_batch r.first (u := h.start) (limit := Conform.rx dst) rfl (valid dialogue) len
  cases r.rest with
  | refused =>
    simp only [Fence.published, List.flatMap_nil, List.append_nil]
    exact here (Nat.le_refl _) next later
  | @drained i cpu io _ a xs dst _ _ session =>
    obtain ⟨idx,ct,endRx⟩ := Conform.advance r.first (u := h.start) rfl rfl rfl
    rw [Nat.zero_add] at ct
    rw [List.append_assoc] at agree
    have le := agree.drop.drop
    rw [← len, ← endRx] at le
    have after := across session ⟨idx,ct⟩ trace le
    change Positions _ _ io.rx _ _ _ _ at after
    rw [endRx,len] at after
    have count := congrArg List.length (Conform.entire r.first (u := h.start) rfl rfl).symm
    simp only [List.length_map] at count
    exact Positions.append (valid dialogue) count (here (Conform.session_rx session) next later) after

#print axioms layout

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
