import FormLang.Architecture.ServiceResidentEnrollDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked

theorem Text.move {m n : Prime.Mem} (t : Text m)
    (eq : ∀ a, (a < 0x11af90 ∨ 0x11b900 ≤ a ∨ a = 0x11b018) → n a = m a) : Text n := by
  have keep (a k : Nat) (away : a + k ≤ 0x11af90 ∨ 0x11b900 ≤ a) :
      ServiceLoader.block (Prime.image n) a k = ServiceLoader.block (Prime.image m) a k := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [eq _ (by omega)]
  exact ⟨(keep _ _ (by decide)).trans t.first, (keep _ _ (by decide)).trans t.bank,
    (keep _ _ (by decide)).trans t.word, (keep _ _ (by decide)).trans t.send,
    (keep _ _ (by decide)).trans t.last, (keep _ _ (by decide)).trans t.data,
    (eq _ (.inr (.inr rfl))).trans t.slot⟩

theorem Text.written {x : XSt} (t : Text x.m.mem) {p : Nat} {bs : Bytes}
    (region : (0x11af90 ≤ p ∧ p + bs.length ≤ 0x11b018) ∨
      (0x11b408 ≤ p ∧ p + bs.length ≤ 0x11b900)) : Text (write x p bs).m.mem := by
  apply t.move
  intro a ha
  apply write_frame
  intro q lo hi
  change a ≠ q - q % 8
  omega

theorem Text.byte {x : XSt} (t : Text x.m.mem) {p : Nat}
    (region : (0x11af90 ≤ p ∧ p < 0x11b018) ∨ (0x11b408 ≤ p ∧ p < 0x11b900))
    (b : UInt8) : Text (store x p b).m.mem := by
  exact t.written (p := p) (bs := [b]) (by simp only [List.length_cons, List.length_nil]; omega)

theorem Text.spill {x : XSt} (t : Text x.m.mem) {p : Nat}
    (lo : 0x11af90 ≤ p) (hi : p < 0x11b018) (n : Nat) : Text (x.setM p n).m.mem := by
  apply t.move
  intro a ha
  simp [X86.upd, show a ≠ p by omega]

#print axioms Text.move
#print axioms Text.written
#print axioms Text.byte
#print axioms Text.spill
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
