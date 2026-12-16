import FormLang.Architecture.ServiceResidentDoneDelay

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- A failed transmit reaches the shared epilogue without advancing the output
cursor. A quiet timeout executes the final decrement, unlike a line error. -/
theorem failed (w : Field) {c : Core} {st : Status} {i j cx : Nat} {v : UInt8}
    (t : Text c.base.m.mem) (p : Traffic.Poll st i (.tx v) j false) :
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
    exact a.join (bad w t err)

#print axioms failed

end FormLang.Architecture.ServiceResidentWitnessElf.Done
