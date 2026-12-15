import FormLang.Architecture.ServiceResidentAbortSplit

/-! Separate invalid batch framing from echo refusal. Once readBatch has
succeeded, readTurn fails exactly at the first missing or wrong ticket.
A short capture models refusal when its missing read returns an error or
times out. The projection does not force a hanging device to complete. -/
namespace FormLang.Architecture.ServiceResident.Abort
open Sys.KResident ServiceResidentWitnessElf

variable {h : Header} {s : State} {b : Batch} {raw wire bad : Bytes}
    {pre post : List Entry} {e : Entry}

def ops (h : Header) (s : State) (b : Batch) (wire : Bytes) :=
  Traffic.intake b ++ (Traffic.publish h.nonce (play s b).after.count (play s b).entries wire).1

/-- The stream stops just after the selected reply and the attempted
field. No later response, probe of an empty queue or NEXT is charged. -/
structure Wire (h : Header) (s : State) (b : Batch) (wire : Bytes)
    (pre : List Entry) (e : Entry) (post : List Entry) (bad : Bytes) : Prop where
  entries : (play s b).entries = pre ++ e::post
  echo : wire = pre.flatMap (Entry.ack h.nonce) ++ bad
  miss : ∀ rest, bad ≠ e.ack h.nonce ++ rest
  refused : Traffic.Refused h s b pre e bad
  rx : Traffic.stream false (ops h s b wire) =
    b.bytes ++ pre.flatMap (Entry.ack h.nonce) ++ Traffic.attempted h.nonce e bad
  tx : Traffic.stream true (ops h s b wire) = (pre ++ [e]).flatMap (Entry.bytes h.nonce)
  sent : (Traffic.stream true (ops h s b wire)).length = 35*(pre.length+1)
  cost : (ops h s b wire).length + (17 - (Traffic.attempted h.nonce e bad).length) +
    52*post.length + 12 = Traffic.batchCost b

theorem Wire.unique {pre' e' post' bad'} (a : Wire h s b wire pre e post bad)
    (b' : Wire h s b wire pre' e' post' bad') :
    pre = pre' ∧ e = e' ∧ post = post' ∧ bad = bad' :=
  Abort.unique a.entries a.echo a.miss b'.entries b'.echo b'.miss

private theorem refused_iff (parsed : readBatch h s raw = some (b,wire)) :
    readTurn h s raw = none ↔ ∀ rest, wire ≠ (play s b).acks h.nonce ++ rest := by
  rw [readTurn,parsed]
  change ((consume ((play s b).acks h.nonce) wire).bind fun rest =>
    some (play s b,rest)) = none ↔ _
  cases t : consume ((play s b).acks h.nonce) wire with
  | some rest => exact iff_of_false (by simp) (fun no => no rest (consume_iff.mp t))
  | none =>
    refine iff_of_true rfl (fun rest eq => ?_)
    have c := consume_iff.mpr eq
    rw [t] at c
    contradiction

theorem wire_iff (parsed : readBatch h s raw = some (b,wire)) :
    readTurn h s raw = none ↔ ∃ pre e post bad, Wire h s b wire pre e post bad := by
  rw [refused_iff parsed]
  constructor
  · intro no
    obtain ⟨pre,e,post,bad,atEntry,rfl,miss⟩ := Abort.split no
    have ok := (readBatch_iff.mp parsed).1
    have refused := Traffic.failed_ack ok atEntry miss
    obtain ⟨_,sent,cost⟩ := Traffic.failed_ack_cost ok atEntry refused
    obtain ⟨a,b',_⟩ := Traffic.exchange_exact h.nonce pre
    obtain ⟨rx,tx,_⟩ := Traffic.intake_exact b
    refine ⟨pre,e,post,bad,atEntry,rfl,miss,refused,?_,?_,sent,cost⟩ <;>
      simp only [ops,refused.stopped,Traffic.stream_append,Traffic.receive_stream,
        Traffic.send_stream,rx,tx,a,b',List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        Bool.false_eq_true,↓reduceIte,List.nil_append,List.append_nil,List.append_assoc]
  · rintro ⟨pre,e,post,bad,a⟩ rest eq
    rw [a.echo,Turn.acks,a.entries,List.flatMap_append,List.flatMap_cons,
      List.append_assoc,List.append_assoc] at eq
    exact a.miss _ (List.append_cancel_left eq)

#print axioms Wire.unique
#print axioms wire_iff
end FormLang.Architecture.ServiceResident.Abort
