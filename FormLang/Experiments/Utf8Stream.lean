import FormLang.Experiments.Utf8Lookup
import FormLang.Experiments.Utf8Spec

namespace FormLang.Utf8.Lookup

def check (p q r c : UInt8) : Bool :=
  flags p.toBitVec c.toBitVec == (if q.toNat ≥ 224 ∨ r.toNat ≥ 240 then 128 else 0)

def stream (p q r : UInt8) : List UInt8 → Bool
  | [] => check p q r 0
  | c :: cs => check p q r c && stream c p q cs

-- The pair lookup defers checking the lead range until the next byte.
private def Allowed (p : UInt8) := p.toNat < 192 ∨ 194 ≤ p.toNat ∧ p.toNat ≤ 244

private theorem pair_iff (p q r c : BitVec 8)
    (h : 224 ≤ q ∨ 240 ≤ r → 128 ≤ p ∧ p < 192) :
    pairRules p c = (if 224 ≤ q ∨ 240 ≤ r then 128 else 0) ↔
      (p < 192 ∨ 194 ≤ p ∧ p ≤ 244) ∧
      (128 ≤ c ∧ c < 192 ↔ 192 ≤ p ∨ 224 ≤ q ∨ 240 ≤ r) ∧
      (p = 224 → 160 ≤ c) ∧ (p = 237 → c < 160) ∧
      (p = 240 → 144 ≤ c) ∧ (p = 244 → c < 144) := by
  unfold pairRules
  bv_decide

private theorem check_iff (p q r c : UInt8)
    (h : 224 ≤ q.toNat ∨ 240 ≤ r.toNat → Cont p) :
    check p q r c = true ↔ Allowed p ∧ (Cont c ↔ Need p.toNat q.toNat r.toNat) ∧
      Second p.toNat c.toNat := by
  rw [check, beq_iff_eq, flags_eq_pairRules]
  have he := pair_iff p.toBitVec q.toBitVec r.toBitVec c.toBitVec
  simp [BitVec.toNat_eq, BitVec.lt_def, BitVec.le_def] at he
  simpa [BitVec.toNat_eq, Allowed, Cont, Need, Second] using he h

private theorem stream_iff (p q r : UInt8) (xs : List UInt8)
    (h : 224 ≤ q.toNat ∨ 240 ≤ r.toNat → Cont p) :
    stream p q r xs = true ↔ Allowed p ∧ Scan p.toNat q.toNat r.toNat xs := by
  induction xs generalizing p q r with
  | nil =>
    rw [stream, check_iff _ _ _ _ h, Scan]
    simp [Cont, Second, Need]
    omega
  | cons c cs ih =>
    rw [stream, Bool.and_eq_true, check_iff _ _ _ _ h, Scan]
    have next (hc : Cont c ↔ Need p.toNat q.toNat r.toNat) :
        224 ≤ p.toNat ∨ 240 ≤ q.toNat → Cont c := by
      intro hn
      apply hc.mpr
      unfold Need
      omega
    constructor
    · rintro ⟨⟨hp, hc, hs⟩, ht⟩
      obtain ⟨ha, ht⟩ := (ih _ _ _ (next hc)).mp ht
      exact ⟨hp, ha, hc, hs, ht⟩
    · rintro ⟨hp, ha, hc, hs, ht⟩
      exact ⟨⟨hp, hc, hs⟩, (ih _ _ _ (next hc)).mpr ⟨ha, ht⟩⟩

theorem stream_iff_valid (xs : List UInt8) : stream 0 0 0 xs = true ↔ Valid xs := by
  rw [stream_iff _ _ _ xs (by simp), ← local_iff_valid]
  simp [Allowed, Local]

end FormLang.Utf8.Lookup
