import FormLang.Backend.Rv64Proof

/-! # Tight instruction capacity for the production RV64 constant lowering -/
namespace FormLang.Stage2.NativeConstant
open Backend.Rv64

/-- The range invariant from `liS_exec` also bounds expansion: two instructions
for the signed 32-bit base case, then a shift and at most one add per digit. -/
private theorem length_aux (rd : Nat) : ∀ f fuel v, f < fuel → -B f ≤ v → v < B f →
    (liS rd fuel v).length ≤ 2 + 2 * f
  | f, fuel + 1, v, hf, hlo, hhi => by
    unfold liS
    split
    · simp; omega
    split
    · dsimp only
      split <;> simp <;> omega
    · rename_i _ h32
      cases f with
      | zero => simp [fits] at h32; simp [B] at hlo hhi; omega
      | succ f =>
        simp only [B] at hlo hhi
        have ih := length_aux rd f fuel ((v - (((v % 4096) + 2048) % 4096 - 2048)) / 4096)
          (by omega) (by omega) (by omega)
        dsimp only
        split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

/-- Each accepted word needs one to eight output slots, independently of `rd`. -/
theorem liS_length (rd n : Nat) (hn : n < 2 ^ 64) :
    1 ≤ (liS rd 12 (toS64 n)).length ∧ (liS rd 12 (toS64 n)).length ≤ 8 := by
  have range : (2 : Int) ^ 63 ≤ B 3 := by decide
  exact ⟨liS_len_pos rd _ _ (by decide), length_aux rd 3 12 _ (by decide)
    (by unfold toS64; split <;> omega) (by unfold toS64; split <;> omega)⟩

/-- Encoding the instructions preserves the same word budget. -/
theorem li_length (rd n : Nat) (hn : n < 2 ^ 64) :
    1 ≤ (li rd n).length ∧ (li rd n).length ≤ 8 := by
  simpa only [li, List.length_map] using liS_length rd n hn

/-- Eight is necessary for this lowering, not a lower bound for other encoders. -/
theorem liS_tight (rd : Nat) :
    ∃ n < 2 ^ 64, (liS rd 12 (toS64 n)).length = 8 :=
  ⟨0x123456789abcdef0, by decide, rfl⟩

end FormLang.Stage2.NativeConstant
