import FormLang.Sys.KResidentStream
import FormLang.Sys.KResidentProof

/-!
# Input-only progress for the resident service

The caller supplies a header and finite batches. No reply, account
postcondition, cursor trajectory, per-step room proof or completed session
is a premise. Canonical outer framing is required. In particular, nothing
is assumed of an inner packet except its length. A faithful echo is built
from each predicted reply. It is not a hardware fairness claim.
-/
namespace FormLang.Sys.KResident
open KReady.Progress

structure Batch.Offer (h : Header) (b : Batch) : Prop where
  mask : BatchMask b.mask
  enabled : b.mask &&& h.enabled = b.mask
  ids : b.packets.map Prod.fst = owners b.mask
  sizes : ∀ p ∈ b.packets, p.2.length ≤ 268

/-- One budget for the entire list, in records rather than batches. -/
structure Offers (h : Header) (start : Nat) (bs : List Batch) : Prop where
  batches : ∀ b ∈ bs, Batch.Offer h b
  room : start + (bs.flatMap Batch.submitted).length < 2^64

variable {h : Header} {b : Batch} {bs more : List Batch} {s u : State}
  {input output : Bytes} {es : List Entry}

theorem Batch.Offer.length (ok : Offer h b) (s : State) :
    (b.order s).length = b.submitted.length := by
  have perm : (b.order s).Perm (owners b.mask) := maskOrder_perm _ _
  rw [perm.length_eq, ← ok.ids]
  simp [Batch.submitted]

theorem Offers.cons : Offers h s.count (b :: bs) ↔
    Batch.Valid h s b ∧ Offers h (play s b).after.count bs := by
  change _ ↔ _ ∧ Offers h (s.count + (b.order s).length) bs
  constructor
  · intro ok
    have a := ok.batches b (by simp)
    have next := ok.room
    rw [List.flatMap_cons,List.length_append,← a.length s] at next
    exact ⟨⟨a.mask.1,a.enabled,a.mask.2,a.ids,a.sizes,by omega⟩,
      fun p hp => ok.batches p (List.mem_cons_of_mem _ hp),by omega⟩
  · rintro ⟨v,tail⟩
    have a : Batch.Offer h b := ⟨⟨v.nonempty,v.maskFits⟩,v.subset,v.ids,v.sizes⟩
    refine ⟨List.forall_mem_cons.mpr ⟨a,tail.batches⟩,?_⟩
    rw [List.flatMap_cons,List.length_append,← a.length s,← Nat.add_assoc]
    exact tail.room

/-- The open prefix has no terminal marker. It can be extended even when
no future batch is known when the current one is delivered. -/
theorem Offers.dialogue (ok : Offers h s.count bs) :
    ∃ i o es u, Stream.replay? h s none (bs.map Batch.bytes) = some ⟨i,o,es,u⟩ ∧
      Dialogue h s (i ++ [0,0]) (o ++ done u.count) bs es u := by
  induction bs generalizing s with
  | nil => exact ⟨[],[],[],s,rfl,.stop s⟩
  | cons b bs ih =>
    obtain ⟨v,tail⟩ := Offers.cons.mp ok
    obtain ⟨i,o,es,u,openRun,run⟩ := ih tail
    have one := Stream.step?_turn_iff.mpr ⟨b,v,rfl,rfl⟩
    refine ⟨b.bytes ++ (play s b).acks h.nonce ++ i, (play s b).bytes h.nonce ++ o,
      (play s b).entries ++ es,u,?_,?_⟩
    · simp [Stream.replay?,one,openRun,Stream.Trace.append,Stream.turnTrace,Stream.echo_turn]
    · simpa only [List.append_assoc] using Dialogue.turn v run

theorem Offers.session (header : Header.Valid h) (ok : Offers h 0 bs) :
    ∃ i o es u, Session i o h bs es u := by
  obtain ⟨_,_,_,_,_,d⟩ := Offers.dialogue (s := h.start) ok
  exact ⟨_,_,_,_,.run header d⟩

private theorem supplied (d : Dialogue h s input output bs es u) (lt : s.count < 2^64) :
    Offers h s.count bs := by
  induction d with
  | stop => exact ⟨by simp,by simpa using lt⟩
  | turn v _ ih => exact Offers.cons.mpr ⟨v,ih v.room⟩

theorem offers_iff : Header.Valid h ∧ Offers h 0 bs ↔ ∃ i o es u, Session i o h bs es u := by
  constructor
  · rintro ⟨valid,ok⟩; exact ok.session valid
  · rintro ⟨_,_,_,_,wire⟩
    cases wire with
    | run header d => exact ⟨header,supplied d (by change 0 < 2^64; decide)⟩

theorem Offers.unique (a : Session input output h bs es u)
    {i o es' u'} (b : Session i o h bs es' u') :
    input = i ∧ output = o ∧ es = es' ∧ u = u' := by
  have x : Stream.predict? h.bytes (bs.map Batch.bytes) [0,0] = some ⟨input,output,es,u⟩ :=
    Stream.predict?_iff.mpr ⟨_,_,rfl,rfl,rfl,a⟩
  have y : Stream.predict? h.bytes (bs.map Batch.bytes) [0,0] = some ⟨i,o,es',u'⟩ :=
    Stream.predict?_iff.mpr ⟨_,_,rfl,rfl,rfl,b⟩
  exact Stream.Trace.mk.inj (Option.some.inj (x.symm.trans y))

#print axioms offers_iff
#print axioms Offers.unique
end FormLang.Sys.KResident
