import FormLang.Architecture.ServicePlatformSerialBudget

namespace FormLang.Architecture.ServicePlatformSerialPlan
open Backend.X64 ServicePlatformQueue ServiceFinish ServicePlatformSerialBudget

private def row (lsr : Nat → Nat) (limit start : Nat) (bs : Receipt.Bytes) : Option Nat :=
  bs.foldlM (fun k _ => poll lsr k (limit - k)) start

variable {lsr other : Nat → Nat} {limit start B j n l i : Nat} {bs : Receipt.Bytes}

private theorem sound (bound : start ≤ limit) (h : row lsr limit start bs = some j) :
    cursor lsr limit start bs = some j ∧ j ≤ limit := by
  unfold row at h
  unfold cursor
  induction bs generalizing start with
  | nil => exact ⟨h, (Option.some.inj h) ▸ bound⟩
  | cons b bs ih =>
    rw [List.foldlM_cons] at h ⊢
    cases p : poll lsr start (limit - start) <;> rw [p] at h
    · contradiction
    rename_i k
    obtain ⟨s,hs,eq,hit,prev⟩ := poll_some_iff.mp p
    have q : poll lsr start limit = some k := poll_some_iff.mpr ⟨s,by omega,eq,hit,prev⟩
    rw [q]
    exact ih (start := k) (by omega) h

private theorem mono (h : cursor lsr B start bs = some j) : start ≤ j := by
  unfold cursor at h
  induction bs generalizing start with
  | nil => exact Nat.le_of_eq (Option.some.inj h)
  | cons b bs ih =>
    rw [List.foldlM_cons] at h
    cases p : poll lsr start B <;> rw [p] at h
    · contradiction
    rename_i k
    obtain ⟨_,_,eq,_⟩ := poll_some_iff.mp p
    exact Nat.le_trans (by omega : start ≤ k) (ih (start := k) h)

private theorem replay (h : cursor lsr B start bs = some j) (bound : j ≤ limit)
    (same : ∀ k < j, BootSerialReturn.thre (lsr k) ↔ BootSerialReturn.thre (other k)) :
    row other limit start bs = some j := by
  unfold cursor at h
  unfold row
  induction bs generalizing start with
  | nil => exact h
  | cons b bs ih =>
    rw [List.foldlM_cons] at h ⊢
    cases p : poll lsr start B <;> rw [p] at h
    · contradiction
    rename_i k
    have le := mono (lsr := lsr) (B := B) (start := k) (bs := bs) (j := j) h
    obtain ⟨s,_,eq,hit,prev⟩ := poll_some_iff.mp p
    have q : poll other start (limit - start) = some k := by
      refine poll_some_iff.mpr ⟨s,by omega,eq,(same _ (by omega)).mp hit,?_⟩
      exact fun t ht ready => prev t ht ((same _ (by omega)).mpr ready)
    rw [q]
    exact ih (start := k) h

/-- Offline model fuel planning, not a device pre-read or a runtime timeout.
Each poll can inspect only the remaining part of the status prefix. -/
def plan (lsr : Nat → Nat) (limit : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let a ← row lsr limit 0 (Receipt.line 0x201000 1 42)
  let d ← row lsr limit a (Receipt.line 0x202000 1 255)
  let j ← row lsr limit d (Receipt.banner true)
  return (j, 715 + 3*a, 716 + 3*(d-a), 173 + 3*(j-d))

private theorem fromCosts (c : Costs lsr j n l i) (bound : j ≤ limit)
    (same : ∀ k < j, BootSerialReturn.thre (lsr k) ↔ BootSerialReturn.thre (other k)) :
    plan other limit = some (j,n,l,i) := by
  obtain ⟨_,a,d,ha,hd,hj,rfl,rfl,rfl⟩ := c
  have dj := mono hj
  have aj := Nat.le_trans (mono hd) dj
  have ra := replay ha (Nat.le_trans aj bound) (other := other) (fun k hk => same k (by omega))
  have rd := replay hd (Nat.le_trans dj bound) (other := other) (fun k hk => same k (by omega))
  simp only [plan, ra, rd, replay hj bound same, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]

theorem plan_eq : plan lsr limit = some (j,n,l,i) ↔ Costs lsr j n l i ∧ j ≤ limit := by
  constructor
  · unfold plan
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    rintro ⟨a,ha,d,hd,k,hk,eq⟩
    obtain ⟨ca,ba⟩ := sound (Nat.zero_le _) ha
    obtain ⟨cd,bd⟩ := sound ba hd
    obtain ⟨ck,bk⟩ := sound bd hk
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    exact ⟨⟨limit,a,d,ca,cd,ck,rfl,rfl,rfl⟩,bk⟩
  · exact fun ⟨c,b⟩ => fromCosts c b (fun _ _ => Iff.rfl)

/-- Only readiness before the returned cursor matters, even with spare capacity. -/
theorem same_prefix (h : plan lsr limit = some (j,n,l,i))
    (same : ∀ k < j, BootSerialReturn.thre (lsr k) ↔ BootSerialReturn.thre (other k)) :
    plan other limit = some (j,n,l,i) :=
  fromCosts (plan_eq.mp h).1 (plan_eq.mp h).2 same

#print axioms plan
#print axioms plan_eq
#print axioms same_prefix
end FormLang.Architecture.ServicePlatformSerialPlan
