import FormLang.Architecture.ServiceResidentEchoPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

def slow : Status := fun i => if i % 1000000 = 999999 then 1 else 0

theorem saturated (w : Reader) (xs : List UInt8) {i : Nat} (start : i % 1000000 = 0) :
    Charge w slow i xs (i + 1000000 * xs.length) true xs
      ((if w = .nonce then 8000006 else 8000008) * xs.length) := by
  induction xs generalizing i with
  | nil => simp; exact .done i
  | cons a xs ih =>
    have offset (k : Nat) (hk : k < 1000000) : (i+k) % 1000000 = k := by
      rw [Nat.add_mod, start, Nat.zero_add, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    have p : Traffic.Poll slow i (.rx a) (i+1000000) true := by
      refine Traffic.ready (n := 999999) ?_ ?_ (by intros; decide)
      · intro k hk
        simp [slow, offset k (by omega), ite_eq_right (Nat.ne_of_lt hk), Traffic.Op.transmit] <;> decide
      · simp [Traffic.Ready, slow, offset 999999 (by decide), Traffic.Op.transmit] <;> decide
    have step := Charge.move p (ih (i := i+1000000) (by simpa using start))
    have price : w.poll slow i (i+1000000) true + w.ticks =
        (if w = .nonce then 8000006 else 8000008) := by
      cases w <;> simp [Reader.poll, Reader.ticks, Transmit.pulse, span, delay] <;> split <;> omega
    rw [price] at step
    rw [List.length_cons, Nat.mul_succ, Nat.mul_succ, Nat.add_comm (_ * xs.length) 1000000,
      ← Nat.add_assoc, Nat.add_comm (_ * xs.length)]
    exact step

#print axioms saturated

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
