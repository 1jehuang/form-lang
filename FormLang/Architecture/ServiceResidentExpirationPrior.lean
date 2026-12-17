import FormLang.Architecture.ServiceResidentExpirationFirst
import FormLang.Architecture.ServiceResidentExpirationSecond
import FormLang.Architecture.ServiceResidentExpirationSuffix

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

/-- Invert the history in order. In particular equal offsets do not let
the two deliveries exchange places, and no positive-length gap is needed. -/
theorem prior (path : Track cl (start s c q u) ls a) (two : ls.length = 2) :
    ∃ tick d i j k, ls = [(i,tick),(i+j,d)] ∧ Prior cl a tick d i j k := by
  cases path with
  | done => contradiction
  | @tick _ h l _ tick _ pre sw tail =>
    obtain ⟨atL,one⟩ := first pre sw
    cases tail with
    | done => simp at two
    | @tick _ mid last _ d _ span again rest =>
      rw [atL] at span
      obtain ⟨j,t,eq,atLast,both⟩ := second one span again
      cases rest with
      | done finish =>
        rw [atLast] at finish
        obtain ⟨k,seen⟩ := suffix both finish
        exact ⟨tick,d,h.index,j,k,by rw [eq],seen⟩
      | tick => simp only [List.length_cons] at two; omega

#print axioms prior

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
