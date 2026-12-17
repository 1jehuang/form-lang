import FormLang.Architecture.ServiceResidentExpirationOrigin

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

theorem count (cut : Cut job a ls rs) :
    (a.credit = 1 ↔ elapsed (dev.plan n) a.index = 2) ∧
    (a.credit = 1 ↔ ls.length = 2) ∧
    (a.credit = 1 → rs = [] ∧ ls = events (dev.plan n) ∧ (dev.plan n).count = 2) := by
  obtain ⟨_, remaining, logged⟩ := cut.balance
  have debit : a.credit + ls.length = 3 := cut.before.bounds.2.1
  refine ⟨by omega, by omega, fun one => ?_⟩
  have bound := (dev.plan n).bound
  have empty : rs = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨empty, by rw [cut.plan, empty, List.append_nil], by omega⟩

theorem last_cut (job : Visit ram dev q c out n u z next o v w) :
    Cut job (Interrupt.finish (dev.plan n) v w) (events (dev.plan n)) [] := by
  exact ⟨(List.append_nil _).symm, job.timeline, .done (Line.refl _), by simp⟩

#print axioms count
#print axioms last_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
