import FormLang.Architecture.ServiceResidentCustodyWitness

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

/-- The batch followed by exactly the preceding tickets. The charge
for row k is already present, before reading *any* byte of its ACK. -/
theorem cut_batch {h : Header} {s : State} {b : Batch} (valid : Batch.Valid h s b) (k : Nat)
    (lt : k < (play s b).entries.length) :
    ∃ rx rest, b.bytes ++ (play s b).acks h.nonce = rx ++ rest ∧
      Charge.entries h s rx = (play s b).entries.take (k+1) ∧ rx.length = b.bytes.length + 17*k := by
  let es := (play s b).entries
  have split : es = es.take k ++ es[k] :: es.drop (k+1) := by
    rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
  have stop := Charge.stopped (bad := []) valid split (by
    intro rest eq
    have size := congrArg List.length eq
    simp [Entry.ack, ticket] at size)
  refine ⟨_, (es[k] :: es.drop (k+1)).flatMap (Entry.ack h.nonce), ?_,
    stop.trans (List.take_succ_eq_append_getElem lt).symm, ?_⟩
  · unfold Turn.acks
    exact congrArg (b.bytes ++ ·) (congrArg (List.flatMap (Entry.ack h.nonce)) split) |>.trans (by
      rw [List.flatMap_append, List.append_nil, List.append_assoc])
  · have ack (e : Entry) := (e.length h.nonce).1
    simp only [List.append_nil, List.length_append, List.length_flatMap, ack, List.map_const',
      List.sum_replicate_nat, List.length_take]
    rw [Nat.min_eq_left (show k ≤ es.length from Nat.le_of_lt lt), Nat.mul_comm]

#print axioms cut_batch

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
