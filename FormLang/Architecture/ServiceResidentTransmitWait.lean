import FormLang.Architecture.ServiceResidentTransmitSense
import FormLang.Architecture.ServiceResidentTransmitCounter
import FormLang.Architecture.ServiceResidentTransmitPrice
import FormLang.Architecture.ServiceResidentTransmitAdvance

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem attempted_base (w : Field) (c : Core) (n : Nat) :
    (attempted w c n).base = c.base := by cases w <;> rfl

variable {st : Status} {c : Core} {i n : Nat}

private theorem delay (w : Field) (t : Text c.base.m.mem) (p : Ports c.base) (le : n ≤ 1000000)
    (q : Traffic.Quiet st true i n) :
    At st (2+8*n) c w.beginPC i (attempted w c n)
      (if n = 1000000 then 0x11e77c else w.poll) (i+n) := by
  induction n with
  | zero => exact limit w t
  | succ n ih =>
    have a := ih (by omega) (fun j hj => q j (by omega))
    rw [ite_eq_right (by omega : n ≠ 1000000)] at a
    have b := quiet (c := attempted w c n) (st := st) (i := i+n) w
      (by rwa [attempted_base]) (by rwa [attempted_base]) (q n (by omega))
    rw [show 2+8*(n+1) = 2+8*n+6+2 by omega]
    exact (a.join b).join (dec w t (by omega : n < 1000000))

/-- A bounded TX poll stops before emission or at refusal in the resident projection. -/
theorem wait (w : Field) {c : Core} {st : Status} {i j : Nat} {x : UInt8} {ok : Bool}
    (t : Text c.base.m.mem) (p : Ports c.base) (h : Traffic.Poll st i (.tx x) j ok) :
    i < j ∧ j-i ≤ 1000000 ∧ ∃ n, At st (pulse st i j ok) c w.beginPC i
      (attempted w c n) (if ok then w.emit else 0x11e77c) j := by
  cases ok <;> simp only [pulse, Bool.false_eq_true, ite_false, ite_true]
  · rcases Hello.failure h with ⟨eq, q, clean⟩ | ⟨n, lt, eq, q, err⟩
    · refine ⟨by omega, by omega, 1000000, ?_⟩
      rw [ite_eq_left clean, show 8*(j-i)+2 = 2+8*1000000 by omega, eq]
      exact delay w t p (Nat.le_refl _) q
    · refine ⟨by omega, by omega, n, ?_⟩
      have a := delay w t p (Nat.le_of_lt lt) q
      rw [ite_eq_right (Nat.ne_of_lt lt)] at a
      rw [ite_eq_right err, show 8*(j-i)-1 = 2+8*n+5 by omega, eq]
      rw [show j-1 = i+n by omega] at err
      exact a.join (bad w (by rwa [attempted_base]) (by rwa [attempted_base]) err)
  · obtain ⟨n, lt, eq, q, r⟩ := Hello.success h
    refine ⟨by omega, by omega, n, ?_⟩
    have a := delay w t p (Nat.le_of_lt lt) q
    rw [ite_eq_right (Nat.ne_of_lt lt)] at a
    rw [show 8*(j-i) = 2+8*n+6 by omega, eq]
    exact a.join (hit w (by rwa [attempted_base]) (by rwa [attempted_base]) r)

#print axioms wait

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
