import FormLang.Sys.KResidentReviewBook
import FormLang.Sys.KResidentReviewBucket

namespace FormLang.Sys.KResident.Review
open KService KServiceSession

def valid (a : Rate.Snapshot) := fits a.account ∧ rateOK a.bucket

def putSnap (a : Rate.Snapshot) := putAccount a.account ++ putBucket a.bucket

def readSnap (bs : Bytes) : Option (Rate.Snapshot × Bytes) := do
  let (a, mid) ← readAccount bs
  let (b, tail) ← readBucket mid
  pure (⟨a, b⟩, tail)

private theorem snap_iff {bs a tail} : readSnap bs = some (a, tail) ↔
    valid a ∧ bs = putSnap a ++ tail := by
  constructor
  · intro ok
    obtain ⟨⟨x, mid⟩, one, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨y, rest⟩, two, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨fit, rfl⟩ := account_iff.mp one
    obtain ⟨rate, rfl⟩ := readBucket_iff.mp two
    exact ⟨⟨fit, rate⟩, (List.append_assoc ..).symm⟩
  · rintro ⟨⟨fit, rate⟩, rfl⟩
    have one := (account_iff (rest := putBucket a.bucket ++ tail)).mpr ⟨fit, rfl⟩
    have two := (readBucket_iff (tail := tail)).mpr ⟨rate, rfl⟩
    simp [readSnap, putSnap, List.append_assoc, one, two]

def encode (m : Book) : Bytes := m.flatMap (fun p => putSnap p.2)

def decode (mask : Nat) (bs : Bytes) : Option Book :=
  match readFields readSnap (owners mask) bs with
  | some (m, []) => some m
  | _ => none

theorem decode_iff {mask bs m} : decode mask bs = some m ↔
    m.map Prod.fst = owners mask ∧ (∀ p ∈ m, valid p.2) ∧ bs = encode m := by
  have rows := fields_iff snap_iff (xs := m) (is := owners mask) (bs := bs) (rest := [])
  simp only [List.append_nil] at rows
  refine Iff.trans ?_ rows
  clear rows
  unfold decode
  split <;> simp_all

theorem decoded_small {mask bs m} (ok : decode mask bs = some m) : Small m := by
  have ids := (decode_iff.mp ok).1
  constructor
  · rw [ids]
    exact List.nodup_range.filter _
  · intro p hp
    have mem := List.mem_map_of_mem (f := Prod.fst) hp
    rw [ids] at mem
    exact List.mem_range.mp (List.mem_filter.mp mem).1

private theorem encode_length (m : Book) : (encode m).length ≤ 33 * m.length := by
  induction m with
  | nil => simp [encode]
  | cons p m ih =>
    change (putSnap p.2 ++ encode m).length ≤ 33 * (m.length + 1)
    simp only [putSnap, putAccount, List.length_append, putLE_length]
    have := bucket_length p.2.bucket
    omega

theorem bounded {mask bs m} (ok : decode mask bs = some m) : bs.length ≤ 528 := by
  rw [(decode_iff.mp ok).2.2]
  exact Nat.le_trans (encode_length m) (Nat.mul_le_mul_left 33 (decoded_small ok).length)

end FormLang.Sys.KResident.Review
