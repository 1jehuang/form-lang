import FormLang.Architecture.ServiceResidentMaskReceive
import FormLang.Architecture.ServiceResidentMaskForever
import FormLang.Architecture.ServiceResidentMaskStuck
import FormLang.Architecture.ServiceResidentMaskBudget

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open Traffic (Quiet Poll)

variable {x : XSt} {s : S} {st d : Status} {f : Supply} {lo hi : Nat}

/-- The data cursor distinguishes the three kinds of returned refusal. -/
inductive Cause (st d : Status) (s t : S) : Prop where
  | low : Poll st s.reads (.idle (d s.rx)) t.reads false → t.rx = s.rx → Cause st d s t
  | high {lo : Nat} : Poll st s.reads (.idle (d s.rx)) lo true →
      Poll st lo (.rx (d (s.rx+1))) t.reads false → t.rx = s.rx+1 → Cause st d s t
  | denied {lo : Nat} : Poll st s.reads (.idle (d s.rx)) lo true →
      Poll st lo (.rx (d (s.rx+1))) t.reads true → pair d s &&& s.r15 ≠ pair d s →
      t.rx = s.rx+2 → Cause st d s t

def Refused (x : XSt) (st d : Status) (f : Supply) (s : S) :=
  ∃ n t, Clock st d f s n t ∧ Returned x t ∧ Cause st d s t ∧
    n ≤ 8*(t.reads-s.reads)+36

def Allowed (st d : Status) (f : Supply) (s : S) :=
  ∃ lo hi t, Seen st d s lo hi ∧ Enough f s.reads (lo-s.reads-1) ∧
    s.reads < lo ∧ lo < hi ∧ hi-lo ≤ 1000000 ∧
    Clock st d f s (acceptedCost (lo-s.reads) (hi-lo)) t ∧
    Selected d s t ∧ t.reads = hi

/-- Exactly the possible first-mask fates in the sequential model. -/
def Outcome (x : XSt) (st d : Status) (f : Supply) (s : S) :=
  Forever st d f s ∨ (∃ n t, Stuck st d f s n t) ∨ Refused x st d f s ∨ Allowed st d f s

/-- Either all requested IRQ0 opportunities exist or one is the first
missing opportunity. Nothing is inferred from later requests. -/
theorem gap (f : Supply) (i limit : Nat) : Enough f i limit ∨
    ∃ k < limit, Enough f i k ∧ ¬Offered f (i+k) := by
  induction limit with
  | zero => exact .inl fun _ h => by omega
  | succ n ih =>
    rcases ih with e | ⟨k,lt,y,no⟩
    · by_cases ok : Offered f (i+n)
      · left
        intro j lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
        · exact e j l
        · exact ok
      · exact .inr ⟨n,by omega,e,ok⟩
    · exact .inr ⟨k,by omega,y,no⟩

theorem Start.starved {n : Nat} (a : Start x s) (q : Quiet st false s.reads n)
    (no : ¬Enough f s.reads n) (d : Status) : ∃ k t, Stuck st d f s k t := by
  rcases gap f s.reads n with yes | ⟨k,lt,en,h⟩
  · contradiction
  obtain ⟨t,b,_⟩ := a.stuck (fun j l => q j (by omega)) en h d
  exact ⟨_,t,b⟩

#print axioms Outcome
#print axioms gap
#print axioms Start.starved

end FormLang.Architecture.ServiceResidentWitnessElf.Mask