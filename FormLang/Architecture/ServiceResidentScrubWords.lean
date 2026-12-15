import FormLang.Architecture.ServiceResidentScrubExact
import FormLang.Architecture.ServiceResidentReturn
import FormLang.Architecture.ServicePlatformInitBytes

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

private theorem transfer {m n : Bytes} (t : Text m)
    (agree : ∀ a : Nat, (a < 0x101000 ∨ 0x11e000 ≤ a) → ¬ Written a → n a = m a) :
    Text n := by
  have block (a k : Nat) (inside : ∀ i : Fin k,
      (a + i.val < 0x101000 ∨ 0x11e000 ≤ a + i.val) ∧ ¬ Written (a + i.val)) :
      ServiceLoader.block n a k = ServiceLoader.block m a k := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    exact agree _ (inside i).1 (inside i).2
  refine ⟨(block _ _ ?_).trans t.route, (block _ _ ?_).trans t.entry,
    (block _ _ ?_).trans t.wipe⟩
  all_goals intro i; unfold Written Scanned; omega

theorem words {ram : BootByteWalk.Bytes} {x : Backend.X64.XSt}
    (keep : ∀ a : Nat, (a < 0x101000 ∨ 0x11e000 ≤ a) →
      x.m.mem a = BootByteWalk.word (image ram) a) : Text (ServicePilotLiveDecode.bytes x) := by
  apply transfer (image_text ram)
  intro a ha _
  exact ServicePlatformInitBytes.readback (image ram) x a (keep _ (by omega))

theorem Text.of_wiped {m n : Bytes} {b : ByteArray} (t : Text m) (h : check b)
    (same : ServiceResidentWipe.wipe b n = ServiceResidentWipe.wipe b m) : Text n := by
  apply transfer t
  intro a _ off
  simpa only [ServiceResidentWipe.exact h, ite_eq_right off] using congrFun same a

#print axioms words
#print axioms Text.of_wiped
end FormLang.Architecture.ServiceResidentWipe.Scrub
