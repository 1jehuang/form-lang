import FormLang.Architecture.ServicePlatformInitDecode

namespace FormLang.Architecture.ServicePlatformStepWidth
open Backend.X64 BootByteWalk ServiceLoader ServicePlatformInitPC

/-- Even malformed instructions fit the fetch window: failed encodings have length zero. -/
theorem width (i : XInstr) : blen i ≤ 15 := by
  unfold blen
  split
  · rename_i bs h
    unfold enc at h
    split at h <;> (try unfold leaSib at h) <;>
      repeat' first | split at h | cases h
    all_goals simp [memB, memW, pushPop, rr, leI, le] <;> (repeat' split) <;> simp
  · decide

private theorem blockPrefix (m : Bytes) (a : Nat) {k n : Nat} (h : k ≤ n) :
    block m a n = block m a k ++ (block m a n).drop k := by
  have cut : (block m a n).take k = block m a k := by
    apply List.ext_getElem
    · simp [block, Nat.min_eq_left h]
    intro j _ _
    simp only [List.getElem_take, block, List.getElem_ofFn]
  rw [← cut, List.take_append_drop]

theorem decode {m base P p i} (d : ServicePlatformInitDecode.Instruction m base P p i) :
    dec (bytesOf (block m (rip base P p) 15)) =
      some (withRel (relAt P p.toNat i) i, blen i) := by
  rw [blockPrefix m _ (width i), bytesOf, List.map_append]
  exact d.decoded _

#print axioms width
#print axioms decode
end FormLang.Architecture.ServicePlatformStepWidth
