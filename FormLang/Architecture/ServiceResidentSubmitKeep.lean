import FormLang.Architecture.ServiceResidentSubmitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

theorem Text.move {m n : Prime.Mem} (t : Text m)
    (same : ∀ a, 0x11e4c0 ≤ a → a < 0x11e808 → n a = m a) : Text n := by
  have keep (a k : Nat) (lo : 0x11e4c0 ≤ a) (hi : a + k ≤ 0x11e808) :
      ServiceLoader.block (Prime.image n) a k = ServiceLoader.block (Prime.image m) a k := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [same _ (by omega) (by omega)]
  exact ⟨(keep _ _ (by decide) (by decide)).trans t.main,
    (keep _ _ (by decide) (by decide)).trans t.tail⟩

theorem Text.byte {x : XSt} (t : Text x.m.mem) {p : Nat}
    (lo : 0x11c100 ≤ p) (hi : p < 0x11d1f0) (v : UInt8) : Text (store x p v).m.mem := by
  apply t.move
  intro a ha hb
  apply ServiceResidentPacked.store_frame
  change a ≠ p - p % 8
  omega

theorem Text.word {x : XSt} (t : Text x.m.mem) {p : Nat}
    (lo : 0x600400 ≤ p) (hi : p < 0x600600) : Text (x.setM p 1).m.mem := by
  apply t.move
  intro a ha hb
  simp [X86.upd, show a ≠ p by omega]

#print axioms Text.move
#print axioms Text.byte
#print axioms Text.word
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
