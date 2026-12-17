import FormLang.Architecture.ServiceResidentAnswerDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

theorem attached {m} (c : Code m) : Text m := by
  have common : (resident.extract 0x1880a 0x18848 == commonBytes) = true := by
    rw [checked_slice]; decide +kernel
  have check : (resident.extract 0x18a01 0x18a19 == checkBytes) = true := by
    rw [checked_slice]; decide +kernel
  have value : (resident.extract 0x18a5e 0x18a82 == valueBytes) = true := by
    rw [checked_slice]; decide +kernel
  constructor <;> rw [c _ _ (by decide) (by decide)]
  · exact congrArg (fun b : ByteArray => b.data.toList) (eq_of_beq common)
  · exact congrArg (fun b : ByteArray => b.data.toList) (eq_of_beq check)
  · exact congrArg (fun b : ByteArray => b.data.toList) (eq_of_beq value)

theorem Text.keep {m n : Prime.Mem} (t : Text m)
    (eq : ∀ a, 0x11e000 ≤ a → a < 0x11ecef → n a = m a) : Text n := by
  refine ⟨Eq.trans ?_ t.common, Eq.trans ?_ t.check, Eq.trans ?_ t.value⟩
  all_goals
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [eq _ (by omega) (by omega)]

theorem Text.store {x : XSt} {p : Nat} (t : Text x.m.mem) (lo : p < 0x11e000) :
    Text (ServiceResidentPacked.store x p 0).m.mem := by
  apply t.keep
  intro a lower _
  apply ServiceResidentPacked.store_frame
  unfold cell
  omega

#print axioms attached
#print axioms Text.keep
#print axioms Text.store

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
