import FormLang.Architecture.ServiceFinish

/-! Exact polling outcomes for arbitrary status streams, without a readiness bound. -/
namespace FormLang.Architecture.ServiceFinish
open BootSerialReturn

variable {lsr : Nat → Nat} {n B j : Nat}

private theorem missed_succ :
    (∀ k < B+1, ¬ thre (lsr (n+k))) ↔
      ¬ thre (lsr n) ∧ ∀ k < B, ¬ thre (lsr (n+1+k)) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), fun k hk => ?_⟩
    rw [show n+1+k = n+k.succ by omega]
    exact h _ (by omega)
  · rintro ⟨head,tail⟩ (_ | k) hk
    · exact head
    · rw [show n+k.succ = n+1+k by omega]
      exact tail k (by omega)

theorem poll_none_iff : poll lsr n B = none ↔ ∀ k < B, ¬ thre (lsr (n+k)) := by
  induction B generalizing n with
  | zero => simp [poll]
  | succ B ih =>
    rw [poll, missed_succ]
    split <;> simp_all [thre]

/-- The returned cursor is one past the first ready sample in the budget. -/
theorem poll_some_iff : poll lsr n B = some j ↔
    ∃ k < B, j = n+k+1 ∧ thre (lsr (n+k)) ∧ ∀ i < k, ¬ thre (lsr (n+i)) := by
  induction B generalizing n with
  | zero => simp [poll]
  | succ B ih =>
    rw [poll]; split
    · rename_i busy
      have miss : ¬ thre (lsr n) := fun h => h busy
      rw [ih]
      constructor
      · rintro ⟨k,hk,eq,hit,prev⟩
        refine ⟨k+1, by omega, by omega, ?_, missed_succ.mpr ⟨miss,prev⟩⟩
        rwa [show n+(k+1) = n+1+k by omega]
      · rintro ⟨_ | k,hk,eq,hit,prev⟩
        · exact (miss hit).elim
        · refine ⟨k, by omega, by omega, ?_, (missed_succ.mp prev).2⟩
          rwa [show n+1+k = n+k.succ by omega]
    · rename_i hit
      constructor
      · intro eq
        exact ⟨0, by omega, (Option.some.inj eq).symm, hit, by simp⟩
      · rintro ⟨k,_,eq,_,prev⟩
        cases k with
        | zero => exact congrArg some eq.symm
        | succ k => exact (prev 0 (by omega) hit).elim

end FormLang.Architecture.ServiceFinish
