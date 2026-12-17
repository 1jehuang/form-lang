import FormLang.Architecture.ServiceResidentCustodyBatch
import FormLang.Architecture.ServiceResidentCustodyFloor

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
theorem within_batch {ram x h f i n bank s st d b j y v rows out} {u : State} {base limit}
    (r : Circulate.BatchRun ram x h f i n bank s st d b j y v rows out)
    (idx : i = u.cursor) (ok : Batch.Valid h u b)
    (start : v.rx = base + b.bytes.length) (stop : Conform.lastRx out ≤ limit)
    (next : List UInt8) (later : List Entry) :
    Positions h u base limit (b.bytes ++ (play u b).acks h.nonce ++ next)
      ((play u b).entries ++ later) rows := by
  intro k row hit
  have lt : k < rows.length := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨fs,frames⟩ := Conform.portion r idx
  have n := congrArg List.length frames
  simp only [List.length_map, List.length_append] at n
  have here : k < (play u b).entries.length := by omega
  obtain ⟨bytes, rest, cut, bill, len⟩ := cut_batch ok k here
  refine ⟨Nat.le_trans (floor r.path hit) stop, bytes, rest ++ next, ?_, ?_, ?_⟩
  · rw [cut, List.append_assoc]
  · have pos : row.io.rx = v.rx + 17*k := (r.path.position hit).2.1
    rw [pos, start, len, Nat.add_assoc]
  · rw [List.take_append_of_le_length here, bill]

/-- A rejected arrival, no data, or a missed wake cannot produce any
publication. A final failed exchange still contributes its last row. -/
theorem within_turn {ram x h f st d irq p rows k m dst u input output bs es w limit}
    (leg : Roundtrip.Turn ram x h f st d irq p rows k m dst)
    (port : Conform.AtPort p u) (spec : Dialogue h u input output bs es w)
    (le : Conform.rx dst ≤ limit) (same : Conform.Agrees d p.io.rx limit input) :
    Positions h u p.io.rx limit input es rows := by
  cases leg with
  | served a r last =>
    obtain ⟨cursor, chunk⟩ := Conform.received a r.loaded
    have stop := Nat.le_trans (Nat.le_of_eq (Conform.arrives last)) le
    have bound := Nat.le_trans (Conform.chain_rx r.path) stop
    obtain ⟨next,sent,tail,later,rfl,rfl,rfl,rfl,_⟩ := Conform.unpack r.loaded.input.1 chunk
      (Nat.le_trans (Nat.le_of_eq cursor.symm) bound) spec same
    exact within_batch r port.index (valid spec) cursor stop next later
  | broken | quiet | parked | stop | declined => intro i row hit; simp at hit

#print axioms within_batch
#print axioms within_turn

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
