import FormLang.Architecture.ServiceResidentDoneBill
import FormLang.Architecture.ServiceResidentDoneShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Includes one source pointer setup. An error jumps to the epilogue
before testing readiness. A timeout includes the final decrement. -/
def price (st : Status) (i j : Nat) (ok : Bool) (n : Nat) :=
  8*(j-i) + 6*n + (if ok then 1 else if st (j-1) &&& 0x1e = 0 then 3 else 0)

theorem add_byte {st : Status} {i j k : Nat} {ok : Bool} {n : Nat} (a : i < j) (b : j ≤ k)
    (more : ok = false → j < k) :
    price st i k ok (n+1)-1 = 8*(j-i)+6+(price st j k ok n-1) := by
  unfold price
  cases ok with
  | false => have := more rfl; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | true => simp only [↓reduceIte]; omega

structure Delivered (c b : Core) (ops : List Traffic.Op) : Prop where
  base : b.base = c.base
  sp : b.sp = c.sp
  rx : b.rx = c.rx
  sent : b.sent = c.sent ++ ops.map Traffic.Op.byte

theorem Delivered.cons {c b : Core} {n : Nat} {v : UInt8} {ops : List Traffic.Op}
    (a : Delivered (wrote (attempted c n) v) b ops) : Delivered c b (.tx v :: ops) := by
  refine ⟨a.base,a.sp,a.rx,?_⟩
  rw [a.sent]
  simp only [wrote,attempted,List.append_assoc,List.cons_append,List.nil_append,List.map_cons,
    Traffic.Op.byte]

theorem Delivered.append {a b c : Core} {xs ys : List Traffic.Op}
    (p : Delivered a b xs) (q : Delivered b c ys) : Delivered a c (xs ++ ys) := by
  refine ⟨q.base.trans p.base,q.sp.trans p.sp,q.rx.trans p.rx,?_⟩
  rw [q.sent,p.sent,List.map_append,List.append_assoc]

#print axioms add_byte
#print axioms Delivered.cons
#print axioms Delivered.append

end FormLang.Architecture.ServiceResidentWitnessElf.Done
