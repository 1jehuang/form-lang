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

theorem first (path : Line (start s c q u) h) (sw : Change cl h tick l) :
    l = ⟨l.restore,h.pc,l.cpu,h.index,2⟩ ∧ One cl tick h.index h.pc h.cpu l.cpu l.restore := by
  have credit : l.credit = 2 := Nat.succ.inj (sw.debit.trans path.credit)
  obtain ⟨y, point⟩ := sw.point
  rw [credit, sw.address, sw.same] at point
  have ref : Segment (entryState s c q u) h.pc h.cpu h.index := path.live
  have eq := (ServicePilotTickCuts.unique point.matched.reference ref).2
  subst y
  have switched := sw.switched
  rw [path.restore, credit] at switched
  refine ⟨?_, ref, switched, point⟩
  rw [← sw.address, ← sw.same, ← credit]

#print axioms first

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
