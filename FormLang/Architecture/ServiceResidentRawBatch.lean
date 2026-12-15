import FormLang.Sys.KResidentOffer
import FormLang.Architecture.ServiceResidentTrafficBytes

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

/-- The first oversized frame follows complete, bounded packets in owner order. -/
structure Oversize (h : Header) (m : Nat) (ps : List (Nat × Bytes)) (lane len : Nat) : Prop where
  nz : m ≠ 0
  fits : m < 2^16
  subset : m &&& h.enabled = m
  rows : ∃ tail, owners m = ps.map Prod.fst ++ lane::tail
  sizes : ∀ p ∈ ps, p.2.length ≤ 268
  large : 268 < len
  width : len < 2^16

def body (m : Nat) (ps : List (Nat × Bytes)) (len : Nat) :=
  (⟨m,ps⟩ : Batch).bytes ++ putLE 2 len

private theorem word {bs : Bytes} (size : 2 ≤ bs.length) :
    ∃ n rest, n < 2^16 ∧ bs = putLE 2 n ++ rest := by
  match bs with
  | a::b::rest => exact ⟨a.toNat + 256*(b.toNat + 256*0), rest,
      (getLE_iff (w := 2)).mp rfl⟩
  | [] | [_] => simp at size

/-- Each remaining owner costs at most two size bytes and 268 body bytes. -/
private theorem packets {h : Header} {s : State} {raw : Bytes} {m : Nat}
    (nz : m ≠ 0) (fits : m < 2^16) (subset : m &&& h.enabled = m)
    (room : s.count + (owners m).length < 2^64)
    (todo : List Nat) (ps : List (Nat × Bytes)) (bs : Bytes)
    (rows : owners m = ps.map Prod.fst ++ todo)
    (sizes : ∀ p ∈ ps, p.2.length ≤ 268)
    (wire : raw = (⟨m,ps⟩ : Batch).bytes ++ bs)
    (budget : 270 * todo.length ≤ bs.length) :
    (∃ qs lane len tail, Oversize h m qs lane len ∧ raw = body m qs len ++ tail) ∨
      ∃ b tail, readBatch h s raw = some (b,tail) := by
  induction todo generalizing ps bs with
  | nil =>
    rw [List.append_nil] at rows
    refine .inr ⟨⟨m,ps⟩, bs, readBatch_iff.mpr ⟨⟨nz, subset, fits, rows.symm, sizes, ?_⟩, wire⟩⟩
    have perm : ((⟨m,ps⟩ : Batch).order s).Perm (owners m) :=
      Sys.KReady.Progress.maskOrder_perm _ _
    rwa [perm.length_eq]
  | cons lane todo ih =>
    rw [List.length_cons, Nat.mul_succ] at budget
    obtain ⟨len, rest, width, rfl⟩ := word (bs := bs) (by omega)
    by_cases large : 268 < len
    · exact .inl ⟨ps, lane, len, rest, ⟨nz, fits, subset, ⟨todo, rows⟩, sizes, large, width⟩,
        by rw [body, List.append_assoc, wire]⟩
    rw [List.length_append, putLE_length] at budget
    have size : (rest.take len).length = len := by rw [List.length_take]; omega
    refine ih (ps ++ [(lane, rest.take len)]) (rest.drop len) ?_ ?_ ?_ ?_
    · simpa using rows
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact sizes p hp
      · obtain rfl := List.mem_singleton.mp hp
        exact Nat.le_trans (Nat.le_of_eq size) (Nat.le_of_not_lt large)
    · simp [wire, Batch.bytes, putPacket, size]
    · rw [List.length_drop]; omega

/-- Exhaustive outer framing on a full batch window, without inner packet assumptions. -/
theorem batch {h : Header} {s : State} {raw : Bytes}
    (room : s.count + 16 < 2^64) (enough : 4322 ≤ raw.length) :
    (∃ tail, raw = [0,0] ++ tail) ∨
    (∃ m tail, m < 2^16 ∧ m &&& h.enabled ≠ m ∧ raw = putLE 2 m ++ tail) ∨
    (∃ m ps lane len tail, Oversize h m ps lane len ∧ raw = body m ps len ++ tail) ∨
    ∃ b tail, readBatch h s raw = some (b,tail) := by
  obtain ⟨m, bs, fits, rfl⟩ := word (bs := raw) (by omega)
  by_cases nz : m = 0
  · subst m; exact .inl ⟨bs, rfl⟩
  right
  by_cases subset : m &&& h.enabled = m
  · right
    have limit : (owners m).length ≤ 16 := by
      simpa [owners] using (List.filter_sublist (l := List.range 16)
        (p := fun i => Sys.KReady.Progress.maskFlag m i != 0)).length_le
    rw [List.length_append, putLE_length] at enough
    rcases packets (s := s) (raw := putLE 2 m ++ bs) nz fits subset (by omega)
      (owners m) [] bs rfl (by simp) (by simp [Batch.bytes]) (by omega) with bad | ok
    · exact .inl ⟨m, bad⟩
    · exact .inr ok
  · exact .inl ⟨m, bs, fits, subset, rfl⟩

end FormLang.Architecture.ServiceResident.Raw
