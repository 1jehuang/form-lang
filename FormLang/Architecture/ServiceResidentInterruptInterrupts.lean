import FormLang.Architecture.ServiceResidentInterruptCredit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickReplay (Segment Match)
open ServicePilotTickSync (Sync)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPrefix (One Two)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Template Path Reference)
open Fence (Outside Alike Probes)
open ServicePilotLiveDecode (Text bytes)
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotCallWarm (prime)
open ServicePilotLoadedText (decodeAt ingress)

variable {n k i j : Nat} {r : Pattern n} {ls rs : List (Nat × Tick)}

/-- Count dispatches through the cut, including all ties. -/
def elapsed (r : Pattern n) (k : Nat) :=
  ((events r).filter fun z => decide (z.1 ≤ k)).length

theorem elapsed_at (eq : events r = ls ++ rs) (before : ∀ z ∈ ls, z.1 ≤ k)
    (after : ∀ z ∈ rs, k < z.1) : elapsed r k = ls.length := by
  rw [elapsed, eq, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr,
    List.append_nil]
  · intro z hz
    simp [Nat.not_le.mpr (after z hz)]
  · intro z hz
    simp [before z hz]

theorem elapsed_twice (a d : Tick) (fit : i+j ≤ n) (k : Nat) :
    elapsed (.twice a d i j fit) k =
      (if i ≤ k then 1 else 0) + (if i+j ≤ k then 1 else 0) := by
  by_cases h : i ≤ k <;> by_cases g : i+j ≤ k <;> simp [elapsed, events, h, g]

theorem all_at_end (r : Pattern n) : elapsed r n = r.count := by
  cases r with
  | quiet => rfl
  | once a i h => simp [elapsed, events, h, Pattern.count]
  | twice a d i j h =>
    rw [elapsed_twice, ite_eq_left (Nat.le_trans (Nat.le_add_right i j) h), ite_eq_left h]
    rfl

#print axioms elapsed_at
#print axioms elapsed_twice
#print axioms all_at_end

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
