import FormLang.Architecture.ServiceResidentDoneDelay
import FormLang.Architecture.ServiceResidentDoneEmit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- A successful poll consumes the quiet samples and one ready sample,
then transmits the byte at the live field cursor. -/
theorem sent (w : Field) {c : Core} {st : Status} {i j cx count k : Nat} {v : UInt8}
    (t : Text c.base.m.mem) (data : Content c.base.m.mem count)
    (pos : c.si = w.base+k) (lt : k < w.size) (val : ((w.bytes count)[k]?).getD 0 = v)
    (p : Traffic.Poll st i (.tx v) j true) :
    i < j ∧ j-i ≤ 1000000 ∧ At st (8*(j-i)+6) c w.beginPC i cx
      (wrote (attempted c (j-i-1)) v) (w.afterByte k) j cx := by
  obtain ⟨n, bound, rfl, q, ready⟩ := Hello.success p
  refine ⟨by omega, by omega, ?_⟩
  have a := delay (cx := cx) w t (Nat.le_of_lt bound) q
  rw [ite_eq_right (Nat.ne_of_lt bound)] at a
  rw [show i+n+1-i-1 = n by omega, show 8*(i+n+1-i)+6 = 2+8*n+6+6 by omega, ← val]
  exact (a.join (hit w t ready)).join (emit w t data pos lt)

#print axioms sent

end FormLang.Architecture.ServiceResidentWitnessElf.Done
