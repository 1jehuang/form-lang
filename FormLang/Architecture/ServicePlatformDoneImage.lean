import FormLang.Architecture.ServicePlatformFinalText
import FormLang.Architecture.ServicePlatformFinalTail

namespace FormLang.Architecture.ServicePlatformDoneImage
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformInitBytes (byte)
open ServiceLoader (block)

abbrev Linked := ServicePlatformFinalText.Linked

theorem keep {m n : Bytes} (h : Linked m)
    (same : ∀ a, (0x100d94 ≤ a ∧ a < 0x100db4) ∨ (0x101031 ≤ a ∧ a < 0x10106b) →
      n a = m a) : Linked n := by
  constructor
  · rw [← h.finish]
    unfold block
    exact congrArg List.ofFn (funext fun j => same _ (by omega))
  · rw [← h.putc]
    unfold block
    exact congrArg List.ofFn (funext fun j => same _ (by omega))
  · rw [← h.message]
    unfold block
    exact congrArg List.ofFn (funext fun j => same _ (by omega))

theorem call {x y : XSt} (h : Linked (byte x))
    (eq : ∀ a, a ≠ BootWrapped.stack true → y.m.mem a = x.m.mem a) : Linked (byte y) := by
  apply keep h
  intro a ha
  have high : 0x10106b ≤ BootWrapped.stack true := by decide
  unfold byte
  rw [eq _ (by omega)]

theorem message {m : Bytes} (h : Linked m) (i : Nat) (hi : i < 16) :
    m (0x100d94+i) = (Receipt.banner true ++ [0])[i]?.getD 0 := by
  have e := h.message
  rw [List.append_assoc (Receipt.banner true ++ [0])] at e
  have lt : i < (Receipt.banner true ++ [0]).length := hi
  have b : i < (block m 0x100d94 32).length := by simp only [block,List.length_ofFn]; omega
  rw [← List.getElem?_append_left (l₂ := Receipt.banner false ++ [0]) lt, ← e,
    getElem?_pos _ i b]
  simp only [block, List.getElem_ofFn, Option.getD_some]

#print axioms keep
#print axioms call
#print axioms message
end FormLang.Architecture.ServicePlatformDoneImage
