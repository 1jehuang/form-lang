import FormLang.Architecture.ServiceResidentPrimeStep
import FormLang.Architecture.ServiceResidentPrimePreserve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

def clearIter (s : S) : S :=
  act .again 2 (act .cmpEnd 6 (act .second 8 (act .bump 4 (act .first 7 s))))

private theorem bump_ax (i : Nat) (lt : i < 256) :
    add (0x600000 + 16*i) 16 64 = 0x600000 + 16*(i+1) := by
  unfold add
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem second_addr (i : Nat) (lt : i < 256) :
    sub (0x600000 + 16*(i+1)) 8 = 0x600008 + 16*i := by
  unfold sub
  rw [show 0x600000 + 16*(i+1) + 2^64 - 8 = 0x600008 + 16*i + 2^64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem clear_iter (s : S) (i : Nat) (lt : i < 256) :
    clearIter (clearing s i) = clearing s (i+1) := by
  have flag : (0x600000 + 16*(i+1) == 0x601000) = (i+1 == 256) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  simp only [clearIter, act, clearing, Nat.ne_of_lt lt, bump_ax i lt,
    second_addr i lt, flag, cleared, Nat.succ_ne_zero, ↓reduceIte, beq_iff_eq]

theorem clear_stores (s : S) (i : Nat) (lt : i < 256) :
    Allowed (clearing s i).ax ∧ Allowed (sub (add (clearing s i).ax 16 64) 8) := by
  simp only [clearing, bump_ax i lt, second_addr i lt]
  constructor <;> right <;> unfold Scheduler.GP <;> omega

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
