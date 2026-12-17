import FormLang.Architecture.ServiceResidentRefusalTapes
import FormLang.Architecture.ServiceResidentRefusalMaxTX
import FormLang.Architecture.ServiceResidentRefusalShift

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
variable {ram f nonce x e v bank fs i j n ops}

/-- Splice a fresh RX status supply just after the completed TX interval.
Keep all earlier polls, even ones outside the local instruction path. -/
theorem splice (s : Transmit.Source ram f nonce x e v bank fs)
    (prior tx rx : Status) (out : List UInt8)
    (walk : Traffic.Walk tx i (Traffic.send (Answer.record v)) j true ops)
    (price : Transmit.bill tx i j true 35 = n) :
    ∃ st t ys, (∀ q, q < i → st q = prior q) ∧ (∀ q, st (t.reads+q) = rx q) ∧
      Transmit.Outcome v st i out j true ys t ∧
      Transmit.bill st i j true ys.length = n := by
  let st : Status := fun q => if q < i then prior q else if q < j then tx q else rx (q-j)
  obtain ⟨t,h⟩ := Transmit.execute s.code s.small s.live walk out
  have lo : i ≤ j := by
    exact Nat.le_trans h.path.causal.1 (Nat.le_of_eq h.reads)
  refine ⟨st,t,ops,?_,?_,h.replay st ?_,?_⟩
  · intro q l
    simp only [st,ite_eq_left l]
  · intro q
    rw [h.reads]
    simp only [st,ite_eq_right (show ¬ j+q < i by omega),ite_eq_right (show ¬ j+q < j by omega),
      Nat.add_sub_cancel_left]
  · intro q a b
    simp only [st,ite_eq_right (Nat.not_lt_of_le a),ite_eq_left b]
  · rw [h.result.2.1.mp rfl]
    exact price

#print axioms splice

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
