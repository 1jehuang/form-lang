import FormLang.Architecture.ServiceResidentMaskFirst
import FormLang.Architecture.ServiceResidentMaskLater

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Traffic

/-- Quiet high-byte polls in the fixed resident projection, including timeout. -/
theorem delay {c : Core} {st d : Status} {i n : Nat} (t : Text c.base.m.mem)
    (bx : c.bx = 0x3fd) (pos : 0 < n) (le : n ≤ 1000000) (q : Quiet st false i n) :
    At st d (8*n+3) c 0x11e428 i 0 {c with si := 1000000-n}
      (if n = 1000000 then 0x11e450 else 0x11e440) (i+n) 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have poll : At st d (8*n+9) c 0x11e428 i 0 {c with si := 1000000-n}
        0x11e44b (i+n+1) 0 := by
      by_cases h : n = 0
      · subst n
        exact start t bx (q 0 pos)
      · have prev := ih (by omega) (by omega) (fun k hk => q k (by omega))
        rw [ite_eq_right (by omega : n ≠ 1000000)] at prev
        exact prev.join (again t bx (q n (by omega)))
    simp only [show 8*(n+1)+3 = 8*n+9+2 by omega,
      show (n+1 = 1000000) ↔ (1000000-(n+1) = 0) by omega]
    exact poll.join (dec (c := {c with si := 1000000-n}) (n := 1000000-(n+1)) t
      (show 1000000-n = 1000000-(n+1)+1 by omega) (by omega))

#print axioms delay

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
