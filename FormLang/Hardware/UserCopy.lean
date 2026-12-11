import FormLang.Failure
import FormLang.Hardware.PagedRam

/-! `copy_from_user` (`Failure.Fixup.UserCopy`) bound to the x86 walk-based
data-access check (`PagedRam.env`). A user byte is readable iff `check`
succeeds; then the copied value is the RAM byte at the checked physical
address. Same scope as `PagedRam`: one frozen snapshot, no concurrent
remapping, no hardware fault priority. -/
namespace FormLang.Hardware.UserCopy
open FormLang.Fixup.UserCopy MemoryAccess

/-- User reads through the x86 page walk of snapshot `s`. -/
def userOf (s : X86.MSt) (limit : Nat) (ram : Ram) (a : Nat) : Option Nat :=
  match check (PagedRam.env s limit) .read a with
  | .ok p => some (ram p).toNat
  | .error _ => none

theorem userOf_none_iff (s : X86.MSt) (limit : Nat) (ram : Ram) (a : Nat) :
    userOf s limit ram a = none ↔ ∃ e, check (PagedRam.env s limit) .read a = .error e := by
  unfold userOf; split <;> simp_all

/-- **x86 `copy_from_user` contract.** Copy `n` bytes from user `src`: the run
returns normally with `rem = n - j`; bytes before `j` passed the x86 check and
were copied from RAM; if `rem ≠ 0` the byte at `src + j` failed the check
(unmapped, permission, or bounds); other destination words are unchanged. -/
theorem x86_contract (s : X86.MSt) (limit : Nat) (ram : Ram) (src d n : Nat) (dst : Nat → Nat) :
    ∃ s' j, Fixup.run sem (prog src d n) table (4 * n + 3) 0 ⟨userOf s limit ram, dst, 0, 0, 0⟩ = .ok s' ∧
      s'.rem = n - j ∧ j ≤ n ∧
      (∀ m < j, ∃ p, check (PagedRam.env s limit) .read (src + m) = .ok p ∧ s'.dst (d + m) = (ram p).toNat) ∧
      (j < n → ∃ e, check (PagedRam.env s limit) .read (src + j) = .error e) ∧
      (∀ x, (∀ m < j, x ≠ d + m) → s'.dst x = dst x) := by
  obtain ⟨s', j, h1, h2, h3, h4, h5, h6⟩ := uc_contract src d n ⟨userOf s limit ram, dst, 0, 0, 0⟩ rfl
  refine ⟨s', j, h1, h2, h3, fun m hm => ?_, fun h => (userOf_none_iff ..).mp (h5 h), h6⟩
  have := h4 m hm
  simp only [userOf] at this; split at this
  · next p hp => exact ⟨p, hp, (Option.some.inj this).symm⟩
  · cases this

end FormLang.Hardware.UserCopy
