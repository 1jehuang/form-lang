import FormLang.Architecture.ServiceResidentGate
import FormLang.Architecture.ServiceResidentPacketKeep
import FormLang.Architecture.ServiceResidentPacketEntry

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
open Sys.KResident hiding Bytes
open Sys.KReady.Progress (Call Round Rounds)
open BootByteWalk (Bytes)

/-- Data released at one particular hit of the scheduler. The starting XSt
for the packet checks is the *same* post-store machine used by Delivery. -/
structure Origin (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (x : XSt)
    (e : Entry) : Prop where
  code : Code x.m.mem
  hit : ∃ z, Gate.Accepted z x e.frame.owner
  served : ∃ n s t fs y k, Controller.Delivery ram f nonce n s t fs x e y k

/-- The predicate can be instantiated by subsequent controller refinements.
Each occurrence stays paired with its own scheduled admission state. -/
inductive Each (P : XSt → Entry → Prop) : List Entry → List XSt → Prop where
  | nil : Each P [] []
  | cons {x xs e es} : P x e → Each P es xs → Each P (e::es) (x::xs)

theorem Each.append {P es xs ds ys} (a : Each P es xs) (b : Each P ds ys) :
    Each P (es++ds) (xs++ys) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

theorem schedule {ram f nonce last x cs es y a k}
    (s : Gate.Serving ram f nonce last x cs es y a k) (code : Code x.m.mem) :
    (∃ xs, Each (Origin ram f nonce) es xs) ∧ Code y.m.mem := by
  induction s with
  | idle miss => exact ⟨⟨[],.nil⟩,code.frame miss.call.frame⟩
  | hit pick _ call d _ ih =>
    have pre := code.frame pick.frame
    obtain ⟨⟨xs,entries⟩,last⟩ := ih (pre.delivered d)
    obtain ⟨_,_,_,_,accepted⟩ := call
    exact ⟨⟨_,.cons ⟨pre,⟨_,accepted⟩,⟨_,_,_,_,_,_,d⟩⟩ entries⟩,last⟩

#print axioms Each.append
#print axioms schedule

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
