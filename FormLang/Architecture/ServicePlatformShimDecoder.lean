import FormLang.Backend.X64GuestShim

/-! Successful shim decoding depends only on the reported instruction prefix. -/
namespace FormLang.Architecture.ServicePlatformShimDecoder
open FormLang.Backend.X64

variable {l : List Nat} {op : Guest.Shim.Op} {n : Nat}

private theorem decodedPrefix (h : Guest.Shim.decode l = some (op,n)) :
    (0 < n ∧ n ≤ 7 ∧ n ≤ l.length) ∧
    ∀ rest, Guest.Shim.decode (l.take n ++ rest) = some (op,n) := by
  -- Split the live decoder once for both projections, including the CMP and JA guards.
  unfold Guest.Shim.decode at h
  split at h <;> try split at h
  all_goals cases h
  all_goals
    refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
    · repeat' apply Nat.succ_le_succ
      exact Nat.zero_le _
    · intro rest
      first | rfl | exact ite_eq_left (by assumption)

theorem length (h : Guest.Shim.decode l = some (op,n)) : 0 < n ∧ n ≤ 7 ∧ n ≤ l.length :=
  (decodedPrefix h).1

theorem tail (h : Guest.Shim.decode l = some (op,n)) (rest : List Nat) :
    Guest.Shim.decode (l.take n ++ rest) = some (op,n) :=
  (decodedPrefix h).2 rest

end FormLang.Architecture.ServicePlatformShimDecoder
