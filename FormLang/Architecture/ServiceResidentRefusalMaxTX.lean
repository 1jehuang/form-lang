import FormLang.Architecture.ServiceResidentRefusalLive

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

def late (i : Nat) : Status := fun n => if (n-i)%1000000 = 999999 then 0x20 else 0

private theorem lateWalk (i : Nat) (bs : List UInt8) (j : Nat) (le : i ≤ j)
    (align : (j-i)%1000000 = 0) :
    Traffic.Walk (late i) j (Traffic.send bs) (j + bs.length*1000000) true (Traffic.send bs) := by
  induction bs generalizing j with
  | nil => exact Traffic.Walk.done j
  | cons b bs ih =>
    rw [List.length_cons, show j + (bs.length+1)*1000000 =
      j+999999+1 + bs.length*1000000 by omega]
    simp only [Traffic.send, List.map_cons]
    refine Traffic.Walk.move (Traffic.ready (n := 999999) ?_ ?_ (by intro; decide))
      (ih (j+999999+1) (by omega) (by omega))
    · intro k hk
      rw [late, ite_eq_right (by omega)]
      simp only [Traffic.Op.transmit]
      decide
    · unfold Traffic.Ready
      rw [late, ite_eq_left (by omega)]
      simp only [Traffic.Op.transmit]
      decide

theorem delayed (v : XSt) (i : Nat) :
    Traffic.Walk (late i) i (Traffic.send (Answer.record v)) (i+35000000) true
      (Traffic.send (Answer.record v)) ∧
    Transmit.bill (late i) i (i+35000000) true 35 = 280000209 := by
  constructor
  · have h := lateWalk i (Answer.record v) i (Nat.le_refl _) (by omega)
    rw [Transmit.length] at h
    exact h
  · rw [Transmit.bill, Transmit.pulse, Nat.add_sub_cancel_left]
    rfl

#print axioms delayed
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
