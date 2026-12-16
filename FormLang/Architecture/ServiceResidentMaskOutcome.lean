import FormLang.Architecture.ServiceResidentMaskWait
import FormLang.Architecture.ServiceResidentMaskPath

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Evidence at the first completion of a live mask, before DONE or
selection (or after RET). No continuation beyond this instruction window. -/
structure Clock (st d : Status) (f : Supply) (s : S) (n : Nat) (t : S) : Prop where
  path : Path st d f n s t
  done : exit t.pc
  first : ∀ k, (∃ v, follow st d f k s = some v ∧ exit v.pc) ↔ k = n
  cost : ∀ k, follow st d f k s ≠ none ↔ k ≤ n
  cuts : ∀ k ≤ n, ∃ v, follow st d f k s = some v ∧ Path st d f k s v ∧
    Path st d f (n-k) v t ∧ (k < n → ¬exit v.pc) ∧ Keeps s.base v.base ∧
    s.reads ≤ v.reads ∧ v.reads ≤ t.reads ∧ s.rx ≤ v.rx ∧ v.rx ≤ t.rx ∧ v.sent = s.sent ∧
    ∀ (alt data : Status) (g : Supply),
      (∀ q, s.reads ≤ q → q < v.reads → alt q = st q) →
      (∀ q, s.rx ≤ q → q < v.rx → data q = d q) →
      (∀ q, s.reads-1 ≤ q → q < v.reads → g q = f q) → follow alt data g k s = some v

/-- Subsequent status/read tapes must begin at the actual end of READY. -/
def pair (d : Status) (s : S) := word (d s.rx) (d (s.rx+1))

def acceptPC (m : Nat) := if m = 0 then 0x11e989 else 0x11e4c0

def pollCost (n : Nat) := 8*(n-1) + (if n = 1 then 6 else 9)

def acceptedCost (lo hi : Nat) := lowCost (lo-1)+6+8+pollCost hi+8+8

structure Selected (d : Status) (s t : S) : Prop where
  pc : t.pc = acceptPC (pair d s)
  subset : pair d s &&& s.r15 = pair d s
  stack : t.sp = 0x11af90
  bp : t.bp = pair d s
  r13 : (machine t).r 13 = pair d s
  r15 : t.r15 = s.r15
  cx : t.cx = 0
  scratch : Enroll.maskAt t.base.m.mem 0x11afce = pair d s
  count : t.rx = s.rx+2

structure Returned (x : XSt) (t : S) : Prop where
  pc : t.pc = 0x1003da
  sp : t.sp = 0x11b020
  zero : t.ax = 0
  regs : ServiceResident.Callee x (machine t)

#print axioms Clock
#print axioms Selected
#print axioms Returned

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
