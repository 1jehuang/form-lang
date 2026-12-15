import FormLang.Architecture.ServicePlatformYieldRead

namespace FormLang.Architecture.ServicePlatformSwitchWindow
open ServicePlatformStepRead

theorem pull {t pc n m bs code out}
    (ok : ServicePlatformFirstResume.pull t pc n m bs = some (code, out)) :
    code = bs ∧ gather t pc m n = some (bs.data.toList, out) := by
  unfold ServicePlatformFirstResume.pull at ok
  cases h : gather t pc m n with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨bytes, post⟩ := pair
    by_cases eq : (ByteArray.mk bytes.toArray) = bs
    · subst bs
      simp [h, guard] at ok
      obtain ⟨rfl, rfl⟩ := ok
      simp
    · simp [h, guard, eq, failure] at ok

theorem block {t pc n m bs code out}
    (ok : ServicePlatformYieldRead.block t pc n m bs = some (code, out)) :
    code = bs ∧ gather t pc m n = some (bs.data.toList, out) := by
  rw [ServicePlatformYieldRead.exact_block] at ok
  exact pull ok

theorem split {t pc m a b data out}
    (ok : gather t pc m (a+b) = some (data, out)) :
    ∃ mid, gather t pc m a = some (data.take a, mid) ∧
      gather t (pc+a) mid b = some (data.drop a, out) := by
  induction a generalizing pc m data with
  | zero => exact ⟨m, by simp [gather], by simpa using ok⟩
  | succ a ih =>
    rw [Nat.succ_add, gather] at ok
    cases first : read t pc m with
    | none => simp [first] at ok
    | some pair =>
      obtain ⟨byte, next⟩ := pair
      cases rest : gather t (pc+1) next (a+b) with
      | none => simp [first, rest] at ok
      | some pair =>
        obtain ⟨tail, post⟩ := pair
        simp [first, rest] at ok
        obtain ⟨rfl, rfl⟩ := ok
        obtain ⟨mid, left, right⟩ := ih rest
        exact ⟨mid, by simp [gather, first, left], by simpa [← Nat.add_assoc, Nat.add_right_comm] using right⟩

end FormLang.Architecture.ServicePlatformSwitchWindow
