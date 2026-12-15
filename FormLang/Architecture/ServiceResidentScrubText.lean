import FormLang.Architecture.ServiceLoader
import FormLang.Architecture.ServiceResidentWipeMemory

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

/-- Only the fixed instruction bytes, without any restriction on adjacent memory. -/
structure Text (m : Bytes) : Prop where
  route : ServiceLoader.block m 0x1003da 14 = routeBytes.data.toList
  entry : ServiceLoader.block m 0x100629 20 = entryBytes.data.toList
  wipe : ServiceLoader.block m 0x11e000 179 = wipeBytes.data.toList

theorem Text.kept {b m} (t : Text m) (h : check b) (n : Nat) : Text (partialWipe b m n) := by
  have frame (a k : Nat) (off : ∀ i : Fin k, ¬ Written (a + i.val)) :
      ServiceLoader.block (partialWipe b m n) a k = ServiceLoader.block m a k := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    exact prefix_frame _ m n _ (mt (store_coverage h _).mp (off i))
  refine ⟨(frame _ _ ?_).trans t.route, (frame _ _ ?_).trans t.entry,
    (frame _ _ ?_).trans t.wipe⟩
  all_goals intro i; unfold Written Scanned; omega

/-- Fetch may extend past the known block. Only the instruction prefix is fixed. -/
theorem window {m pc a n xs k} (block : ServiceLoader.block m a n = xs)
    (lo : a ≤ pc) (hi : pc+k ≤ a+n) (width : k ≤ 12) :
    ∃ tail, ServiceLoader.block m pc 12 = ((xs.drop (pc-a)).take k) ++ tail := by
  subst xs
  refine ⟨(ServiceLoader.block m pc 12).drop k, ?_⟩
  suffices (ServiceLoader.block m pc 12).take k =
      ((ServiceLoader.block m a n).drop (pc-a)).take k by
    rw [← this, List.take_append_drop]
  apply List.ext_getElem
  · simp only [ServiceLoader.block, List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i _ _
    simp only [ServiceLoader.block, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    omega

end FormLang.Architecture.ServiceResidentWipe.Scrub
