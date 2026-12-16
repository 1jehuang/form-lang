import FormLang.Architecture.ServiceResidentScrubExact
import FormLang.Architecture.ServiceResidentReturn
import FormLang.Architecture.ServicePlatformInitBytes

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

/-- Only the return page and the terminal writer page participate in fetch. -/
def Site (a : Nat) := a < 0x101000 ∨ (0x11e000 ≤ a ∧ a < 0x11f000)

private theorem transfer {m n : Bytes} (t : Text m)
    (agree : ∀ a : Nat, Site a → ¬ Written a → n a = m a) :
    Text n := by
  have block (a k : Nat) (inside : ∀ i : Fin k,
      Site (a + i.val) ∧ ¬ Written (a + i.val)) :
      ServiceLoader.block n a k = ServiceLoader.block m a k := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    exact agree _ (inside i).1 (inside i).2
  refine ⟨(block _ _ ?_).trans t.route, (block _ _ ?_).trans t.entry,
    (block _ _ ?_).trans t.wipe⟩
  all_goals intro i; unfold Site Written Scanned; omega

theorem words {ram : BootByteWalk.Bytes} {x : Backend.X64.XSt}
    (keep : ∀ a : Nat, (a < 0x101000 ∨ 0x11e000 ≤ a) →
      x.m.mem a = BootByteWalk.word (image ram) a) : Text (ServicePilotLiveDecode.bytes x) := by
  apply transfer (image_text ram)
  intro a ha _
  unfold Site at ha
  exact ServicePlatformInitBytes.readback (image ram) x a (keep _ (by omega))

theorem Text.move {x y : Backend.X64.XSt} (text : Text (ServicePilotLiveDecode.bytes x))
    (frame : ∀ a : Nat, Site a → y.m.mem a = x.m.mem a) :
    Text (ServicePilotLiveDecode.bytes y) := by
  apply transfer text
  intro a ha _
  change ServicePlatformInitBytes.byte y a = ServicePlatformInitBytes.byte x a
  unfold ServicePlatformInitBytes.byte
  rw [frame _ (by unfold Site at *; omega)]

theorem Text.of_wiped {m n : Bytes} {b : ByteArray} (t : Text m) (h : check b)
    (same : ServiceResidentWipe.wipe b n = ServiceResidentWipe.wipe b m) : Text n := by
  apply transfer t
  intro a _ off
  simpa only [ServiceResidentWipe.exact h, ite_eq_right off] using congrFun same a

#print axioms words
#print axioms Text.move
#print axioms Text.of_wiped
end FormLang.Architecture.ServiceResidentWipe.Scrub
