import FormLang.Architecture.ServiceResidentTrafficOrder
import FormLang.Architecture.ServiceResidentTrafficSites

/-!
# Acknowledgement cuts in the resident's publication order

Compare little-endian fields after reading each whole field, not one byte at
a time. With a short capture this models refusal once the next missing byte
times out or errors. The line-status proof is separate. A failed echo does
not roll back a reply or its service step. It excludes all later replies,
the final probe and NEXT in this projection. Account history here describes
the executed prefix, not persistent memory after terminal erasure.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Traffic
open Sys.KResident

/-- The inlined nonce reader also goes directly to 0x77c on failure. A
short field cannot equal its fixed-width expected value. The later fields
are irrelevant once an earlier comparison failed (`ack_pc`). -/
def ackTarget (nonce : Nat) (e : Entry) (wire : Bytes) (more : Bool) :=
  let serial := wire.drop 8
  let lane := serial.drop 8
  ackPC (read resident) (wire.take 8 == putLE 8 nonce)
    ((serial.take 8).length == 8) (serial.take 8 == putLE 8 e.number)
    ((lane.take 1).length == 1) (lane.take 1 == [UInt8.ofNat e.frame.owner]) more

/-- Only the prefix through the failing field is read. -/
def attempted (nonce : Nat) (e : Entry) (wire : Bytes) :=
  if wire.take 8 != putLE 8 nonce then wire.take 8
  else if (wire.drop 8).take 8 != putLE 8 e.number then wire.take 16
  else wire.take 17

theorem attempted_limit (nonce : Nat) (e : Entry) (wire : Bytes) :
    (attempted nonce e wire).length ≤ 17 := by
  unfold attempted
  split
  · rw [List.length_take]; omega
  · split <;> rw [List.length_take] <;> omega

theorem ack_match (nonce : Nat) (e : Entry) (rest : Bytes) (more : Bool) :
    ackTarget nonce e (e.ack nonce ++ rest) more = if more then 0x541 else 0xb05 := by
  simp only [ackTarget, ack_pc, Entry.ack, ticket, List.append_assoc,
    List.take_left' (putLE_length ..), List.drop_left' (putLE_length ..), putLE_length]
  simp

/-- Exactly the existing seventeen-byte ticket permits continuation. -/
theorem ack_refused {nonce : Nat} {e : Entry} {wire : Bytes} (more : Bool) :
    ackTarget nonce e wire more = 0x77c ↔ ∀ rest, wire ≠ e.ack nonce ++ rest := by
  constructor
  · rintro fail rest rfl
    rw [ack_match] at fail
    split at fail <;> contradiction
  · intro bad
    simp only [ackTarget, ack_pc, Bool.and_eq_true, beq_iff_eq]
    split
    · rename_i ok
      obtain ⟨⟨⟨⟨a,_⟩,b⟩,_⟩,c⟩ := ok
      apply (bad (((wire.drop 8).drop 8).drop 1) _).elim
      rw [Entry.ack, ticket, ← a, ← b, ← c, List.append_assoc, List.append_assoc,
        List.take_append_drop, List.take_append_drop, List.take_append_drop]
    · rfl

/-- Return the operations performed and any live continuation. Only an
exhausted, fully acknowledged entry list permits NEXT. -/
def publish (nonce count : Nat) : List Entry → Bytes → List Op × Option Bytes
  | [], wire => (advance count, some wire)
  | e::es, wire =>
    if ackTarget nonce e wire (!es.isEmpty) = 0x77c then
      (send (e.bytes nonce) ++ receive (attempted nonce e wire), none)
    else
      let r := publish nonce count es (wire.drop 17)
      (send (e.bytes nonce) ++ receive (e.ack nonce) ++ r.1, r.2)

theorem publish_prefix (nonce count : Nat) (pre es : List Entry) (wire : Bytes) :
    publish nonce count (pre ++ es) (pre.flatMap (Entry.ack nonce) ++ wire) =
      let r := publish nonce count es wire
      (exchange nonce pre ++ r.1, r.2) := by
  induction pre with
  | nil => rfl
  | cons e pre ih =>
    rw [List.cons_append, List.flatMap_cons, List.append_assoc, publish]
    have pass : ackTarget nonce e (e.ack nonce ++ (pre.flatMap (Entry.ack nonce) ++ wire))
        (!(pre ++ es).isEmpty) ≠ 0x77c := by
      rw [ack_match]; split <;> decide
    rw [ite_eq_right pass, List.drop_left' (e.length nonce).1, ih]
    simp [exchange]

theorem publish_exact (nonce count : Nat) (es : List Entry) (rest : Bytes) :
    publish nonce count es (es.flatMap (Entry.ack nonce) ++ rest) =
      (exchange nonce es ++ advance count, some rest) := by
  simpa [publish] using publish_prefix nonce count es [] rest

/-- The current reply is visible, including its new sequence number. The
unacknowledged suffix is not dispatched in this protocol projection. -/
structure Refused (h : Header) (s : State) (b : Batch) (pre : List Entry) (e : Entry)
    (wire : Bytes) : Prop where
  destination : ∀ more, ackTarget h.nonce e wire more = 0x77c
  stopped : publish h.nonce (play s b).after.count (play s b).entries
      (pre.flatMap (Entry.ack h.nonce) ++ wire) =
    (exchange h.nonce pre ++ send (e.bytes h.nonce) ++ receive (attempted h.nonce e wire), none)
  reads : (attempted h.nonce e wire).length ≤ 17
  rejected : ∀ rev k, loop h k s (b.bytes ++ (pre.flatMap (Entry.ack h.nonce) ++ wire)) rev = none
  number : e.number = s.count + pre.length + 1
  prefixHistory : ∃ t, History s.count (bank s.accounts) (pre ++ [e]) e.number t ∧
    e.post = t e.frame.owner

/-- A debit is present as soon as the record is published in memory.
It does not require a successful OUT, a ticket read or any following step. -/
theorem publication_history {s b pre e post} (cut : (play s b).entries = pre ++ e::post) :
    e.number = s.count + pre.length + 1 ∧
      ∃ t, History s.count (bank s.accounts) (pre ++ [e]) e.number t ∧ e.post = t e.frame.owner := by
  have tr := play_history s b
  rw [cut] at tr
  obtain ⟨t, initial, rest⟩ := tr.split
  cases rest with
  | cons step _ => exact ⟨rfl, _, initial.append (.cons step (.nil _ _)), rfl⟩

theorem failed_ack {h s b pre e post wire} (ok : Batch.Valid h s b)
    (cut : (play s b).entries = pre ++ e::post)
    (bad : ∀ rest, wire ≠ e.ack h.nonce ++ rest) : Refused h s b pre e wire := by
  have fail (more) := (ack_refused more).mpr bad
  obtain ⟨num, hist⟩ := publication_history cut
  refine ⟨fail, ?_, attempted_limit _ _ _, ?_, num, hist⟩
  · rw [cut, publish_prefix, publish, ite_eq_left (fail _)]
    simp only [List.append_assoc]
  · intro rev k
    apply refuse_ack ok _ _ rev k
    intro later eq
    rw [Turn.acks, cut, List.flatMap_append, List.flatMap_cons, List.append_assoc,
      List.append_assoc] at eq
    exact bad _ (List.append_cancel_left eq)

/-- The whole batch was already staged. The deficit is exactly the
unread part of this ACK, later exchanges and the absent NEXT marker. -/
theorem failed_ack_cost {h s b pre e post wire} (ok : Batch.Valid h s b)
    (cut : (play s b).entries = pre ++ e::post) (fail : Refused h s b pre e wire) :
    let r := publish h.nonce (play s b).after.count (play s b).entries
      (pre.flatMap (Entry.ack h.nonce) ++ wire)
    let ops := intake b ++ r.1
    let seen := (attempted h.nonce e wire).length
    (stream false ops).length = b.bytes.length + 17*pre.length + seen ∧
      (stream true ops).length = 35*(pre.length+1) ∧
      ops.length + (17-seen) + 52*post.length + 12 = batchCost b := by
  have count := (batch_exact ok).entries
  rw [cut, List.length_append, List.length_cons] at count
  have le := fail.reads
  obtain ⟨acks, replies⟩ := entries_length pre h.nonce
  obtain ⟨a, t, _⟩ := exchange_exact h.nonce pre
  obtain ⟨rx, tx, _⟩ := intake_exact b
  dsimp only
  rw [fail.stopped, length (intake b ++ _)]
  simp only [stream_append, receive_stream, send_stream, a, t, rx, tx, Bool.false_eq_true,
    ↓reduceIte, List.length_append, List.length_nil, acks, replies, (e.length h.nonce).2,
    batch_length, batchCost]
  omega

/-- An old ticket in the same session cannot advance a different reply.
Appending an arbitrary later suffix cannot repair a full wrong ticket. -/
theorem wrong_echo {input output h rs es u e f} (run : Session input output h rs es u)
    (he : e ∈ es) (hf : f ∈ es) (diff : e.number ≠ f.number) (tail : Bytes) (more : Bool) :
    ackTarget h.nonce e (f.ack h.nonce ++ tail) more = 0x77c := by
  apply (ack_refused more).mpr
  intro rest eq
  have tickets := run.ack_exact hf tail
  rw [eq, run.ack_exact he] at tickets
  exact diff (congrArg (fun p => p.2.1) (Option.some.inj tickets))

#print axioms publish_exact
#print axioms publication_history
#print axioms failed_ack
#print axioms failed_ack_cost
#print axioms wrong_echo

end FormLang.Architecture.ServiceResidentWitnessElf.Traffic
