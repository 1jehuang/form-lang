import FormLang.Architecture.ServiceResidentNotifySense
import FormLang.Architecture.ServiceResidentNotifyCounter
import FormLang.Architecture.ServiceResidentNotifySetup
import FormLang.Architecture.ServiceResidentNotifyEmit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
variable {st : Status} {c : Core} {i n cx : Nat}

theorem Ready.attempt (t : Ready c) (n : Nat) : Ready (attempted c n) :=
  ⟨t.code,t.bx,t.tx⟩

theorem Ready.write (t : Ready c) (v : UInt8) : Ready (wrote c v) :=
  ⟨t.code,t.bx,t.tx⟩

/-- EDI starts afresh for each byte. Each unsuccessful sample uses eight
instructions. The millionth reaches the common epilogue without an OUT. -/
theorem delay (w : Field) (t : Ready c) (le : n ≤ 1000000)
    (q : Traffic.Quiet st true i n) :
    At st (2+8*n) c w.beginPC i cx (attempted c n)
      (if n = 1000000 then 0x11e450 else w.poll) (i+n) cx := by
  induction n with
  | zero => exact limit w t
  | succ n ih =>
    have a := ih (by omega) (fun j hj => q j (by omega))
    rw [ite_eq_right (by omega : n ≠ 1000000)] at a
    have b := quiet (c := attempted c n) (cx := cx) (st := st) (i := i+n) w (t.attempt n) (q n (by omega))
    rw [show 2+8*(n+1) = 2+8*n+6+2 by omega]
    exact (a.join b).join (dec w t (by omega : n < 1000000))

/-- A failed transmit reaches the shared epilogue without advancing the output
cursor. A quiet timeout executes the final decrement, unlike a line error. -/
theorem failed (w : Field) {c : Core} {st : Status} {i j cx : Nat} {v : UInt8}
    (t : Ready c) (p : Traffic.Poll st i (.tx v) j false) :
    i < j ∧ j-i ≤ 1000000 ∧ ∃ n,
      At st (if st (j-1) &&& 0x1e = 0 then 8*(j-i)+2 else 8*(j-i)-1)
        c w.beginPC i cx (attempted c n) 0x11e450 j cx := by
  rcases Hello.failure p with ⟨eq, q, clean⟩ | ⟨n, lt, eq, q, err⟩
  · refine ⟨by omega, by omega, 1000000, ?_⟩
    rw [ite_eq_left clean, show 8*(j-i)+2 = 2+8*1000000 by omega, eq]
    exact delay w t (Nat.le_refl _) q
  · refine ⟨by omega, by omega, n, ?_⟩
    have a := delay (cx := cx) w t (Nat.le_of_lt lt) q
    rw [ite_eq_right (Nat.ne_of_lt lt)] at a
    rw [ite_eq_right err, show 8*(j-i)-1 = 2+8*n+5 by omega, eq]
    rw [show j-1 = i+n by omega] at err
    exact a.join (bad w (t.attempt n) err)

/-- A successful poll consumes the quiet samples and one ready sample,
then transmits the byte at the live field cursor. -/
theorem sent (w : Field) {c : Core} {st : Status} {i j cx count k : Nat} {v : UInt8}
    (t : Ready c) (data : Content c.base.m.mem count)
    (pos : c.si = w.base+k) (lt : k < w.size) (val : ((w.bytes count)[k]?).getD 0 = v)
    (p : Traffic.Poll st i (.tx v) j true) :
    i < j ∧ j-i ≤ 1000000 ∧ At st (8*(j-i)+6) c w.beginPC i cx
      (wrote (attempted c (j-i-1)) v) (w.afterByte k) j cx := by
  obtain ⟨n, bound, rfl, q, ready⟩ := Hello.success p
  refine ⟨by omega, by omega, ?_⟩
  have a := delay (cx := cx) w t (Nat.le_of_lt bound) q
  rw [ite_eq_right (Nat.ne_of_lt bound)] at a
  rw [show i+n+1-i-1 = n by omega, show 8*(i+n+1-i)+6 = 2+8*n+6+6 by omega, ← val]
  exact (a.join (hit w (t.attempt n) ready)).join (emit w (t.attempt n) data pos lt)

#print axioms Ready.attempt
#print axioms Ready.write
#print axioms delay
#print axioms failed
#print axioms sent

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
