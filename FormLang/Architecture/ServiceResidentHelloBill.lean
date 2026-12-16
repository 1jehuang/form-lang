import FormLang.Architecture.ServiceResidentHelloDefs
import FormLang.Architecture.ServiceResidentAbortCause
import FormLang.Architecture.ServiceResidentAbortWalk

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

def bill (s : ServicePilotWirePoll.Status) (j : Nat) (ok : Bool) (n : Nat) : Nat :=
  8*j + 6*n + (if ok then 0 else if s (j-1) &&& 0x1e = 0 then 4 else 0)

private theorem size : (Traffic.send bytes).length = 7 := by decide +kernel
private theorem fixed : Traffic.idles (Traffic.send bytes) = 0 := by decide +kernel

theorem bound {s j pass ops} (p : Traffic.Walk s 0 (Traffic.send bytes) j pass ops) :
    (pass = true → ops = Traffic.send bytes ∧ 98 ≤ bill s j pass ops.length ∧
      bill s j pass ops.length ≤ 56000042) ∧
    (pass = false → ops.length < 7 ∧ 8 ≤ bill s j pass ops.length ∧
      bill s j pass ops.length ≤ 56000040) := by
  obtain ⟨_, _, _, walk, lo, hi, full⟩ := ServiceResident.Abort.finite s 0 _ fixed
  obtain ⟨rfl, rfl, rfl⟩ := walk.unique p
  have len := size
  constructor
  · rintro rfl
    refine ⟨full rfl, ?_⟩
    have eq := congrArg List.length (full rfl)
    simp only [bill, ↓reduceIte] at lo hi ⊢
    omega
  · rintro rfl
    obtain ⟨_, _, _, splitAtOp, _⟩ := p.failed
    rw [splitAtOp, List.length_append, List.length_cons] at len
    simp only [bill, Bool.false_eq_true, ↓reduceIte] at lo hi ⊢
    split <;> omega

#print axioms bound

end FormLang.Architecture.ServiceResidentWitnessElf.Hello
