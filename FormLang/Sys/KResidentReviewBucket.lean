import FormLang.Sys.KResidentRateBucket
import FormLang.Sys.KResidentFraming

namespace FormLang.Sys.KResident.Review
open KService

def rateOK (b : Rate.Bucket) : Prop := match b with
  | none => True
  | some r => -(2^63 : Int) ≤ r.updated ∧ r.updated < 2^63 ∧
      r.credit ≤ (Rate.burst - 1) * Rate.period

/-- Bias signed timestamps so both endpoints fit the unsigned eight-byte field. -/
def putBucket (b : Rate.Bucket) : Bytes := match b with
  | none => [0]
  | some r => 1 :: (putLE 8 (r.updated + 2^63).toNat ++ putLE 8 r.credit)

def readBucket (bs : Bytes) : Option (Rate.Bucket × Bytes) := match bs with
  | [] => none
  | tag :: rest =>
    if tag = 0 then some (none, rest)
    else if tag = 1 then do
      let (stamp, mid) ← getLE 8 rest
      let (credit, tail) ← getLE 8 mid
      if credit ≤ (Rate.burst - 1) * Rate.period then
        some (some ⟨(stamp : Int) - 2^63, credit⟩, tail)
      else none
    else none

theorem readBucket_iff {bs b tail} : readBucket bs = some (b, tail) ↔
    rateOK b ∧ bs = putBucket b ++ tail := by
  constructor
  · intro ok
    unfold readBucket at ok
    split at ok
    · contradiction
    split at ok
    · cases ok
      subst_vars
      exact ⟨trivial, rfl⟩
    split at ok
    · obtain ⟨⟨stamp, mid⟩, ep, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨credit, rest⟩, gas, eq⟩ := Option.bind_eq_some_iff.mp more
      dsimp only at eq
      split at eq
      · cases eq
        clear ok more
        obtain ⟨fits, rfl⟩ := getLE_iff.mp ep
        obtain ⟨_, rfl⟩ := getLE_iff.mp gas
        subst_vars
        constructor
        · simp only [rateOK]; omega
        · simp [putBucket]
      · contradiction
    · contradiction
  · rintro ⟨valid, rfl⟩
    cases b with
    | none => rfl
    | some r =>
      obtain ⟨lo, hi, cap⟩ := valid
      have ts : (r.updated + 2^63).toNat < 256^8 := by omega
      have cr : r.credit < 256^8 := by unfold Rate.burst Rate.period at cap; omega
      have back : ((r.updated + 2^63).toNat : Int) - 2^63 = r.updated := by omega
      simp only [putBucket, List.cons_append, List.append_assoc, readBucket,
        ite_eq_right (by decide : (1 : UInt8) ≠ 0), ite_true, getLE_putLE 8 _ _ ts,
        Option.bind_eq_bind, Option.bind, getLE_putLE 8 _ _ cr, ite_eq_left cap, back]

theorem bucket_length (b : Rate.Bucket) : (putBucket b).length ≤ 17 := by
  cases b <;> simp [putBucket, putLE_length]

end FormLang.Sys.KResident.Review
