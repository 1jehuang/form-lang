import FormLang.Architecture.ServiceResidentDoneSetup
import FormLang.Architecture.ServiceResidentDoneSense
import FormLang.Architecture.ServiceResidentDoneCounter

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st : Status} {c : Core} {i n cx : Nat}

/-- EDI starts afresh for each byte. Each unsuccessful sample uses eight
instructions. The millionth reaches the common epilogue without an OUT. -/
theorem delay (w : Field) (t : Text c.base.m.mem) (le : n ≤ 1000000)
    (q : Traffic.Quiet st true i n) :
    At st (2+8*n) c w.beginPC i cx (attempted c n)
      (if n = 1000000 then 0x11e450 else w.poll) (i+n) cx := by
  induction n with
  | zero => exact limit w t
  | succ n ih =>
    have a := ih (by omega) (fun j hj => q j (by omega))
    rw [ite_eq_right (by omega : n ≠ 1000000)] at a
    have b := quiet (c := attempted c n) (cx := cx) (st := st) (i := i+n) w t (q n (by omega))
    rw [show 2+8*(n+1) = 2+8*n+6+2 by omega]
    exact (a.join b).join (dec w t (by omega : n < 1000000))

#print axioms delay

end FormLang.Architecture.ServiceResidentWitnessElf.Done
