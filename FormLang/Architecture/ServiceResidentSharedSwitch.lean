import FormLang.Architecture.ServiceResidentSharedDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open BootByteWalk (Bytes)

theorem hello_enter (m : Bytes) (p : Prime.S) :
    Hello.enter (setup m p) = prior m (Hello.enter p) := by
  unfold Hello.enter
  split <;> split <;> first | rfl | contradiction

theorem hello_hand (m : Bytes) (x : XSt) (ie : Bool) (p : Prime.S) (u : Hello.S) :
    Hello.hand x ie (setup m p) u = prior m (Hello.hand x ie p u) := by
  unfold Hello.hand
  split <;> rfl

theorem receive (m : Bytes) (x : XSt) (h : Hello.State) :
    Nonce.enter x (prior m h) = install m (Nonce.enter x h) := by
  cases h with
  | serial p u => simp only [prior, Nonce.enter]; split <;> rfl
  | _ => rfl

theorem finish (m : Bytes) (x : XSt) (ie : Bool) (p : Prime.S) (s : S) :
    Nonce.hand x ie (setup m p) (input m s) = install m (Nonce.hand x ie p s) := by
  by_cases h : s.pc = 0x1003da <;> simp only [Nonce.hand, input, h, ↓reduceIte] <;> rfl

#print axioms hello_enter
#print axioms hello_hand
#print axioms receive
#print axioms finish
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
