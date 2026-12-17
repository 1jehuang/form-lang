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

/-- Classify the handler observation at the cut, without executing either branch. -/
theorem dispatch (cut : Cut job a ls rs) (raised : irr 0 = true) :
    let state := view (load pilot ram) a.restore a.cpu a.pc
    let observed := ServicePilotHandler.handle resident (entry a.cpu state dev.setup.gf)
    TimerGate.Delivered a.cpu state dev.setup.gf irr ∧
    (observed = some ⟨.retire,true,0⟩ ↔ a.credit = 1) ∧
    (observed = some ⟨.dispatch,true,a.credit-1⟩ ↔ 1 < a.credit) := by
  have timer := cut.safe.1.timer
  refine ⟨TimerGate.deliver_prefix timer _ _ raised, ?_⟩
  obtain ⟨three, two, one⟩ := TimerGate.outcomes timer dev.setup.gf irr raised
  have debit : a.credit + ls.length = 3 := cut.before.bounds.2.1
  have positive := cut.balance.2.1
  have cases : a.credit = 1 ∨ a.credit = 2 ∨ a.credit = 3 := by omega
  rcases cases with h | h | h
  · simp [one h, h]
  · simp [two h, h]
  · simp [three h, h]

#print axioms dispatch
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
