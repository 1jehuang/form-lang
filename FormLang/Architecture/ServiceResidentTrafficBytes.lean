import FormLang.Sys.KResidentProof
import FormLang.Sys.KReadyProgressResident

/-!
# Resident wire traffic

Count one data-port transfer per byte of the two existing resident streams.
A completed dialogue pays for every submitted envelope, including undecodable
inner packets. `NEXT` and `DONE` carry the sequence count, not the scheduler's
private ring cursor. Bounds scale with the number of completed batches.
No line-status reads or elapsed times are charged here.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Traffic
open Sys.KResident Sys.KServiceSession

/-- Body bytes only, excluding the two-byte size of each outer frame. -/
def payload (b : Batch) := (b.packets.map fun p => p.2.length).sum

def batchCost (b : Batch) := 14 + 54*b.packets.length + payload b

def received (h : Header) (s : State) (b : Batch) := b.bytes ++ (play s b).acks h.nonce

def sent (h : Header) (s : State) (b : Batch) := (play s b).bytes h.nonce

theorem header_length (h : Header) : h.bytes.length = 10 + 16*h.accounts.length := by
  simp [Header.bytes, putAccount, putLE_length, List.length_flatMap, List.map_const',
    List.sum_replicate_nat, Nat.mul_comm, ← Nat.add_assoc]

theorem batch_length (b : Batch) : b.bytes.length = 2 + 2*b.packets.length + payload b := by
  simp only [Batch.bytes, List.length_append, putLE_length, payload]
  induction b.packets with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, putPacket, putLE_length,
      List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem entries_length (es : List Entry) (nonce : Nat) :
    (es.flatMap (Entry.ack nonce)).length = 17*es.length ∧
    (es.flatMap (Entry.bytes nonce)).length = 35*es.length := by
  induction es with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, (e.length nonce).1, (e.length nonce).2,
      List.length_cons, ih.1, ih.2]
    omega

private theorem owner_limit (m : Nat) : (owners m).length ≤ 16 := by
  simpa [owners] using (List.filter_sublist (l := List.range 16)
    (p := fun i => Sys.KReady.Progress.maskFlag m i != 0)).length_le

private theorem sizes {xs : List (Nat × Bytes)} (ok : ∀ p ∈ xs, p.2.length ≤ 268) :
    (xs.map fun p => p.2.length).sum ≤ 268*xs.length ∧
    ((xs.map fun p => p.2.length).sum = 268*xs.length ↔ ∀ p ∈ xs, p.2.length = 268) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨le, eq⟩ := ih tail
    rw [List.map_cons, List.sum_cons, List.length_cons, List.forall_mem_cons, ← eq]
    omega

/-- The ticket is 8 bytes of nonce, 8 of sequence and 1 owner. Each reply
also carries tag, value, post-epoch and post-fuel. The successful batch has
one mask and one NEXT marker, irrespective of how the cursor wraps. -/
structure BatchCost (h : Header) (s : State) (b : Batch) : Prop where
  entries : (play s b).entries.length = b.packets.length
  rx : (received h s b).length = 2 + 19*b.packets.length + payload b
  tx : (sent h s b).length = 12 + 35*b.packets.length
  both : (received h s b).length + (sent h s b).length = batchCost b
  maxRx : (received h s b).length ≤ 4594
  maxTx : (sent h s b).length ≤ 572
  limit : batchCost b ≤ 5166
  tight : batchCost b = 5166 ↔ b.packets.length = 16 ∧ ∀ p ∈ b.packets, p.2.length = 268

theorem batch_exact {h s b} (ok : Batch.Valid h s b) : BatchCost h s b := by
  have count : (play s b).entries.length = b.packets.length := by
    simpa [Batch.submitted] using ok.permutation.length_eq
  have max : b.packets.length ≤ 16 := by
    simpa [← ok.ids] using owner_limit b.mask
  obtain ⟨bytes, full⟩ := sizes ok.sizes
  have fields := entries_length (play s b).entries h.nonce
  have rx : (received h s b).length = 2 + 19*b.packets.length + payload b := by
    rw [received, List.length_append, batch_length, Turn.acks, fields.1, count]
    omega
  have tx : (sent h s b).length = 12 + 35*b.packets.length := by
    simp only [sent, Turn.bytes, List.length_append, fields.2, count, putLE_length,
      show "NEXT".toUTF8.toList.length = 4 by decide +kernel]
    omega
  refine ⟨count, rx, tx, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [batchCost, payload, ← full] at * <;> omega

private theorem dialogue {h s bs out rs es u} (d : Dialogue h s bs out rs es u) :
    bs.length = 2 + 2*rs.length + 19*es.length + (rs.map payload).sum ∧
    (rs.map batchCost).sum = 14*rs.length + 54*es.length + (rs.map payload).sum ∧
    (rs.map batchCost).sum ≤ 5166*rs.length := by
  induction d with
  | stop => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | @turn s b bs out rs es u ok _ ih =>
    have cost := batch_exact ok
    have rx := cost.rx
    have bound := cost.limit
    unfold received at rx
    rw [List.length_append]
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_append, cost.entries,
      batchCost] at ih rx bound ⊢
    omega

/-- Exact invoice for an accepted capture, including both directions of
startup, every batch and the final zero mask plus DONE with the last count. -/
structure Invoice (input output : Bytes) (h : Header) (rs : List Batch) (es : List Entry)
    (u : State) : Prop where
  cursor : u.cursor = (rs.map Batch.mask).foldl Sys.KReady.Progress.nextStart 15
  count : u.count = es.length
  packets : (rs.map payload).sum = (es.map fun e => e.frame.packet.length).sum
  rx : input.length = 12 + 16*h.accounts.length + 2*rs.length + 19*es.length + (rs.map payload).sum
  tx : output.length = 32 + 12*rs.length + 35*es.length
  both : input.length + output.length = 44 + 16*h.accounts.length + (rs.map batchCost).sum
  expanded : input.length + output.length =
    44 + 16*h.accounts.length + 14*rs.length + 54*u.count + (rs.map payload).sum
  limit : input.length + output.length ≤ 300 + 5166*rs.length

private theorem flat_payload (rs : List Batch) :
    (rs.map payload).sum = ((rs.flatMap Batch.submitted).map fun f => f.packet.length).sum := by
  induction rs with
  | nil => rfl
  | cons b rs ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp [Batch.submitted, payload, Function.comp_def]

theorem session_exact {input output h rs es u} (run : Session input output h rs es u) :
    Invoice input output h rs es u := by
  have cursor := (Sys.KReady.Progress.session_order run).2.1
  have count := run.numbers.1
  have output := run.output_length
  have packets : (rs.map payload).sum = (es.map fun e => e.frame.packet.length).sum := by
    have eq := (run.submitted.1.map (fun f => f.packet.length)).sum_nat
    rw [List.map_map] at eq
    exact (flat_payload rs).trans eq.symm
  cases run with
  | run valid d =>
    obtain ⟨rx, total, limit⟩ := dialogue d
    have max : h.accounts.length ≤ 16 := by simpa [← valid.ids] using owner_limit h.enabled
    rw [List.length_append] at output
    refine ⟨cursor, count, packets, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [List.length_append, header_length] <;> omega

theorem oracle_exact {input output} (ok : oracle input = some output) :
    ∃ h rs es u, Session input output h rs es u ∧ Invoice input output h rs es u := by
  obtain ⟨h, rs, es, u, run⟩ := oracle_iff.mp ok
  exact ⟨h, rs, es, u, run, session_exact run⟩

/-- Malformation changes neither the owner's balance nor any other account.
It still advances the global sequence and incurs the full ticket and reply. -/
theorem malformed {input output h rs pre e tail u}
    (run : Session input output h rs (pre ++ e::tail) u) (bad : e.frame.decode = none) :
    ∃ t, History 0 (bank h.accounts) pre pre.length t ∧
      e.number = pre.length + 1 ∧ e.response = .rejected ∧ e.post = t e.frame.owner ∧
      (e.ack h.nonce).length = 17 ∧ (e.bytes h.nonce).length = 35 ∧
      History (pre.length + 1) t tail u.count (bank u.accounts) := by
  obtain ⟨t, first, rest⟩ := run.history.split
  rw [Nat.zero_add] at first rest
  cases rest with
  | cons step more =>
    obtain ⟨rfl,rfl⟩ := step.malformed_unchanged bad
    exact ⟨_, first, rfl, rfl, rfl, (Entry.length _ _).1, (Entry.length _ _).2, more⟩

/-- An empty inner packet is not an empty batch. The four bytes of batch
input before the ticket are mask 1 and little-endian length zero. -/
theorem empty_packet :
    ∃ input output h b e u, Session input output h [b] [e] u ∧ b.bytes = [1,0,0,0] ∧
      e.frame.packet = [] ∧ e.response = .rejected ∧ u.count = 1 ∧
      batchCost b = 68 ∧ input.length = 49 ∧ output.length = 79 := by
  let h : Header := ⟨1,1,[(0,⟨9,17⟩)]⟩
  let b : Batch := ⟨1,[(0,[])]⟩
  have hv : h.Valid := ⟨by decide, by decide, by decide, by decide, by decide +kernel,
    by simp [h, fits]⟩
  have bv : b.Valid h h.start := ⟨by decide, by decide, by decide, by decide +kernel,
    by simp [b], by decide +kernel⟩
  have frame : (play h.start b).entries.map Entry.frame = [⟨0,[]⟩] :=
    List.perm_singleton.mp bv.permutation
  obtain ⟨e, only, eq⟩ := List.map_eq_singleton_iff.mp frame
  have run := Session.run hv (.turn bv (.stop _))
  rw [only, List.append_nil] at run
  obtain ⟨_, _, _, reject, _⟩ := malformed (pre := []) (e := e) (tail := []) run
    (by rw [eq]; rfl)
  have bill := session_exact run
  exact ⟨_, _, h, b, e, _, run, by decide +kernel, by rw [eq], reject,
    bill.count, by decide +kernel, bill.rx, bill.tx⟩

private def full : Header := ⟨1,0xffff,(owners 0xffff).map fun i => (i,⟨0,0⟩)⟩
private def jumbo : Batch := ⟨0xffff,(owners 0xffff).map fun i => (i,List.replicate 268 0)⟩

private theorem width : (owners 0xffff).length = 16 := by decide +kernel

private theorem full_order (s : State) : (jumbo.order s).length = 16 :=
  (Sys.KReady.Progress.maskOrder_perm s.cursor 0xffff).length_eq.trans width

private theorem jumbo_valid {s : State} (room : s.count + 16 < 2^64) : jumbo.Valid full s := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by rw [full_order]; exact room⟩
  · simp [jumbo, Function.comp_def, -List.reduceReplicate]
  · simp [jumbo, -List.reduceReplicate]

private theorem filled (n : Nat) (s : State) (room : s.count + 16*n < 2^64) :
    ∃ bs out es u, Dialogue full s bs out (List.replicate n jumbo) es u ∧ es.length = 16*n := by
  induction n generalizing s with
  | zero => exact ⟨_, _, _, _, .stop _, rfl⟩
  | succ n ih =>
    have count : (play s jumbo).after.count = s.count + 16 :=
      congrArg (s.count + ·) (full_order s)
    obtain ⟨bs, out, es, u, d, len⟩ := ih (play s jumbo).after (by omega)
    have ok := jumbo_valid (s := s) (by omega)
    rw [List.replicate_succ]
    refine ⟨_, _, _, _, .turn ok d, ?_⟩
    rw [List.length_append, (batch_exact ok).entries, len]
    simp only [jumbo, List.length_map, width]
    omega

/-- Simultaneous attainment, not separate maxima of incompatible streams.
No service evaluation by the kernel is needed for this family of witnesses. -/
theorem attainable (n : Nat) (room : 16*n < 2^64) :
    ∃ input output h rs es u, oracle input = some output ∧ Session input output h rs es u ∧
      rs.length = n ∧ (∀ b ∈ rs, batchCost b = 5166) ∧
      input.length = 268 + 4594*n ∧ output.length = 32 + 572*n := by
  have hv : full.Valid := by
    refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
    · simp [full, Function.comp_def]
    · simp [full, fits]
  obtain ⟨bs, out, es, u, d, len⟩ := filled n full.start (by simpa [Header.start] using room)
  have run := Session.run hv d
  have tight : batchCost jumbo = 5166 := by
    apply (batch_exact (jumbo_valid (s := full.start) (by decide))).tight.mpr
    simp [jumbo, width, -List.reduceReplicate]
  have bill := session_exact run
  have tx := bill.tx
  have total := bill.both
  have count : full.accounts.length = 16 := by simp only [full, List.length_map, width]
  simp only [count, List.map_replicate, List.sum_replicate_nat,
    List.length_replicate, tight, len] at total tx
  exact ⟨_, _, _, _, _, _, oracle_iff.mpr ⟨_, _, _, _, run⟩, run, List.length_replicate,
    by simp [tight], by omega, by omega⟩

#print axioms batch_exact
#print axioms oracle_exact
#print axioms malformed
#print axioms empty_packet
#print axioms attainable

end FormLang.Architecture.ServiceResidentWitnessElf.Traffic
