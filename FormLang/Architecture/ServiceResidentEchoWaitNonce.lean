import FormLang.Architecture.ServiceResidentEchoSense
import FormLang.Architecture.ServiceResidentEchoCounter

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
private theorem nonceDelay {c : Core} {st d : Status} {i r cx n : Nat}
    (t : Text c.base.m.mem) (le : n ≤ 1000000) (q : Traffic.Quiet st false i n) :
    PollAt st d (2+8*n) c 0x11ea3b i r cx
      (if n = 1000000 then 0x11e77c else 0x11ea4f) (i+n) (1000000-n) := by
  induction n with
  | zero => exact limit t
  | succ n ih =>
    have a := ih (by omega) (fun j hj => q j (by omega))
    rw [ite_eq_right (by omega : n ≠ 1000000)] at a
    have b := a.join (quiet .nonce t (q n (by omega)))
    simp only [show 2+8*(n+1) = 2+8*n+6+2 by omega,
        show n+1 = 1000000 ↔ 1000000-n = 1 by omega]
    exact b.join (decrement .nonce t (by omega) (by omega))

theorem wait_nonce {c : Core} {st d : Status} {i r j : Nat} {x : UInt8} {ok : Bool}
    (t : Text c.base.m.mem) (p : Traffic.Poll st i (.rx x) j ok) :
    At st d (Transmit.pulse st i j ok) c 0x11ea3b i r c
      (if ok then 0x11ea82 else 0x11e77c) j r := by
  apply At.of_poll
  intro cx
  cases ok <;> simp only [Transmit.pulse, Bool.false_eq_true, ite_false, ite_true]
  · rcases Nonce.failure p with ⟨eq, q, clean⟩ | ⟨n, lt, eq, q, err⟩
    · rw [ite_eq_left clean, show 8*(j-i)+2 = 2+8*1000000 by omega, eq]
      exact ⟨_, nonceDelay t (Nat.le_refl _) q⟩
    · have a := nonceDelay (cx := cx) (d := d) (r := r) t (Nat.le_of_lt lt) q
      rw [ite_eq_right (Nat.ne_of_lt lt)] at a
      rw [ite_eq_right err, show 8*(j-i)-1 = 2+8*n+5 by omega, eq]
      rw [show j-1 = i+n by omega] at err
      exact ⟨_, a.join (bad .nonce t err)⟩
  · obtain ⟨n, lt, eq, q, ready⟩ := Nonce.success p
    have a := nonceDelay (cx := cx) (d := d) (r := r) t (Nat.le_of_lt lt) q
    rw [ite_eq_right (Nat.ne_of_lt lt)] at a
    rw [show 8*(j-i) = 2+8*n+6 by omega, eq]
    exact ⟨_, a.join (hit .nonce t ready)⟩

#print axioms wait_nonce

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
