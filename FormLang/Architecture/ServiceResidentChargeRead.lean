import FormLang.Architecture.ServiceResidentTrafficAck

/-! Recover the executed service entries from the bytes actually received.
A complete batch starts service, and the first missing or unequal echo ends
it *after* the current publication. A prefix is not evidence of delivery,
durable settlement or an authenticated origin. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Sys.KResident

variable {h : Header} {s : State} {b : Batch} {raw bad : Bytes} {pre post : List Entry} {e : Entry}

/-- Keep the entry even if the first TX or RX poll of its record fails. -/
def issued (nonce : Nat) : List Entry → Bytes → List Entry
  | [], _ => []
  | e :: es, raw => e :: match consume (e.ack nonce) raw with
    | none => []
    | some tail => issued nonce es tail

private def scan (h : Header) : Nat → State → Bytes → List Entry
  | 0, _, _ => []
  | n+1, s, raw =>
    match readBatch h s raw with
    | none => []
    | some (b,wire) =>
      let t := play s b
      match consume (t.acks h.nonce) wire with
      | none => issued h.nonce t.entries wire
      | some tail => t.entries ++ scan h n t.after tail

def entries (h : Header) (s : State) (raw : Bytes) := scan h (raw.length+1) s raw

def ledger (rx : Bytes) : List Entry :=
  match readHeader rx with
  | none => []
  | some (h,tail) => entries h h.start tail

private theorem stable (h : Header) (s : State) (raw : Bytes) (n m : Nat)
    (lo : raw.length ≤ n) (hi : raw.length ≤ m) : scan h (n+1) s raw = scan h (m+1) s raw := by
  induction n generalizing s raw m with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero lo)
    subst raw; rfl
  | succ n ih =>
    cases m with
    | zero =>
      have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hi)
      subst raw; rfl
    | succ m =>
      rw [scan,scan]
      split
      · rfl
      rename_i b w read
      dsimp only
      split
      · rfl
      rename_i tail got
      have size := congrArg List.length (readBatch_iff.mp read).2
      have used := congrArg List.length (consume_iff.mp got)
      have min : 2 ≤ b.bytes.length := by simp [Batch.bytes,putLE_length]
      rw [List.length_append] at size used
      exact congrArg (_ ++ ·) (ih _ _ _ (by omega) (by omega))

theorem empty (bad : readBatch h s raw = none) : entries h s raw = [] := by
  rw [entries,scan,bad]

theorem whole (ok : Batch.Valid h s b) (tail : Bytes) :
    entries h s (b.bytes ++ ((play s b).acks h.nonce ++ tail)) =
      (play s b).entries ++ entries h (play s b).after tail := by
  have read := (readBatch_iff (rest := (play s b).acks h.nonce ++ tail)).mpr ⟨ok,rfl⟩
  have consumed := (consume_iff (pre := (play s b).acks h.nonce) (rest := tail)).mpr rfl
  unfold entries
  rw [stable _ _ _ _ ((b.bytes ++ ((play s b).acks h.nonce ++ tail)).length+1) (Nat.le_refl _) (by omega),scan,read]
  dsimp only
  rw [consumed]
  dsimp only
  exact congrArg (_ ++ ·) (stable _ _ _ _ _ (by simp; omega) (Nat.le_refl _))

theorem stopped (ok : Batch.Valid h s b) (atEntry : (play s b).entries = pre ++ e::post)
    (miss : ∀ rest, bad ≠ e.ack h.nonce ++ rest) :
    entries h s (b.bytes ++ (pre.flatMap (Entry.ack h.nonce) ++ bad)) = pre ++ [e] := by
  have read := (readBatch_iff (rest := pre.flatMap (Entry.ack h.nonce) ++ bad)).mpr ⟨ok,rfl⟩
  have cut : consume (e.ack h.nonce) bad = none := by
    cases r : consume (e.ack h.nonce) bad with
    | none => rfl
    | some rest => exact (miss rest (consume_iff.mp r)).elim
  have lose : consume ((play s b).acks h.nonce) (pre.flatMap (Entry.ack h.nonce) ++ bad) = none := by
    cases r : consume ((play s b).acks h.nonce) (pre.flatMap (Entry.ack h.nonce) ++ bad) with
    | none => rfl
    | some rest =>
      have eq := consume_iff.mp r
      rw [Turn.acks,atEntry,List.flatMap_append,List.flatMap_cons,List.append_assoc,List.append_assoc] at eq
      exact (miss _ (List.append_cancel_left eq)).elim
  rw [entries,scan,read]
  dsimp only
  rw [lose,atEntry]
  clear read lose atEntry
  induction pre with
  | nil => rw [List.nil_append,List.flatMap_nil,List.nil_append,issued,cut]; rfl
  | cons a pre ih =>
    simp only [List.cons_append,List.flatMap_cons,List.append_assoc,issued,consume_iff.mpr rfl,ih]

#print axioms empty
#print axioms whole
#print axioms stopped
end FormLang.Architecture.ServiceResident.Charge
