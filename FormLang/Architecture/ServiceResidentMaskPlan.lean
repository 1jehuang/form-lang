import FormLang.Architecture.ServiceResidentMaskRepeat
import FormLang.Architecture.ServiceResidentMaskOutcome
import FormLang.Architecture.ServiceResidentMaskClock
import FormLang.Architecture.ServiceResidentMaskNoWake

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- First two wire bytes after READY, including the canonical empty stop. -/
def requested : List Batch → Nat
  | [] => 0
  | b::_ => b.mask

def remainder (h : Header) (bs : List Batch) := (Traffic.rounds h h.start bs).drop 2

/-- This describes the complete first mask, not the rest of an accepted
batch. Supply is needed only for the low-byte misses, never for high RX. -/
structure Seen (st d : Status) (s : S) (lo hi : Nat) : Prop where
  low : Traffic.Poll st s.reads (.idle (d s.rx)) lo true
  high : Traffic.Poll st lo (.rx (d (s.rx+1))) hi true
  ok : pair d s &&& s.r15 = pair d s

/-- Halted precisely at a real CALL for which the environment does not
provide a recognized wake. The current LSR sample has already been read. -/
structure Stuck (st d : Status) (f : Supply) (s : S) (n : Nat) (t : S) : Prop where
  path : Path st d f n s t
  park : Parked t
  quiet : Traffic.Quiet st false s.reads (t.reads-s.reads)
  consumed : t.rx = s.rx
  absent : ¬ Offered f (t.reads-1)
  cost : ∀ k, follow st d f k s ≠ none ↔ k ≤ n
  cuts : ∀ k ≤ n, ∃ v, Path st d f k s v ∧ v.rx = s.rx ∧ ¬exit v.pc

/-- Unbounded clean waiting. Every finite fuel is executable, without
reading any UART data or inventing a readiness or timeout transition. -/
structure Forever (st d : Status) (f : Supply) (s : S) : Prop where
  quiet : ∀ n, Traffic.Quiet st false s.reads n
  supply : ∀ n, Enough f s.reads n
  every : ∀ k, ∃ t, Path st d f k s t ∧ t.rx = s.rx ∧ ¬exit t.pc
  progress : ∀ n, ∃ t, Path st d f (lowCost n) s t ∧ t.reads = s.reads+n ∧
    t.rx = s.rx ∧ t.pc = lowPC n

#print axioms Seen
#print axioms Stuck
#print axioms Forever

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
