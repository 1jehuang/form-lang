import FormLang.Architecture.ServiceResidentExpirationFired
import FormLang.Architecture.ServiceResidentExpirationDispatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed start events elapsed)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {irr : Nat → Bool} {stop : XSt}
variable {job : Visit ram dev q c out n u z next o v w}

theorem trigger (cut : Cut job a ls rs) (raised : irr 0 = true) :
    (∃ stop, Fired job a irr stop) ↔ elapsed (dev.plan n) a.index = 2 := by
  rw [← (count cut).1]
  constructor
  · rintro ⟨_, hit⟩
    exact (dispatch cut raised).2.1.mp hit.gate.2.1
  · exact fun last => fire cut last raised

theorem twice (p : Pattern n) (k : Nat) :
    elapsed p k = 2 ↔ ∃ (t d : Tick) (i j : Nat), events p = [(i,t),(i+j,d)] ∧ i+j ≤ k := by
  cases p with
  | quiet => simp [elapsed, events]
  | once t i fit =>
    by_cases h : i ≤ k <;> simp [elapsed, events, h]
  | twice t d i j fit =>
    rw [Interrupt.elapsed_twice]
    constructor
    · intro h
      exact ⟨t, d, i, j, rfl, by split at h <;> split at h <;> omega⟩
    · rintro ⟨_, _, _, _, log, bound⟩
      simp only [events, List.cons.injEq, Prod.mk.injEq] at log
      have last : i+j ≤ k := by omega
      simp [last, Nat.le_trans (Nat.le_add_right i j) last]

#print axioms trigger
#print axioms twice
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
