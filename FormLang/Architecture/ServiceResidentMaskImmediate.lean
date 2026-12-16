import FormLang.Architecture.ServiceResidentMaskFates

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {f : Supply} {s t : S} {x : XSt} {n : Nat}

/-- Two immediate polls require no timer opportunities in the resident projection. -/
theorem Start.now (a : Start x s) (d : Status) (f : Supply)
    (ok : pair d s &&& s.r15 = pair d s) :
    ∃ u, Clock (fun _ => 0x21) d f s 36 u ∧ Selected d s u ∧ u.reads = s.reads+2 := by
  have seen : Seen (fun _ => 0x21) d s (s.reads+1) (s.reads+2) := by
    have hit : (0x21 : UInt8) &&& 0x1e = 0 ∧ (0x21 : UInt8) &&& 1 ≠ 0 := by decide
    refine ⟨?_, ?_, ok⟩ <;>
      exact Traffic.ready (n := 0) (fun _ lt => by omega) hit (fun _ => by decide)
  obtain ⟨_, _, _, u, clock, sel, reads⟩ := a.accept (f := f) seen (fun _ lt => by omega)
  rw [show s.reads+2-(s.reads+1) = 1 by omega, Nat.add_sub_cancel_left] at clock
  exact ⟨u, clock, sel, reads⟩

/-- No accepted projected clock can exit before step 36. -/
theorem minimum {lo hi} (l : 0 < lo) (h : 0 < hi) (cap : hi ≤ 1000000)
    (v : Clock st d f s (acceptedCost lo hi) t) :
    ∀ k, k < 36 → ¬∃ u, follow st d f k s = some u ∧ exit u.pc := by
  intro k lt exited
  exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (charge l h cap).1)) ((v.first k).mp exited)

#print axioms Start.now
#print axioms minimum

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
