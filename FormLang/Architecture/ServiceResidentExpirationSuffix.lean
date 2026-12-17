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

/-- Recover the last restore state even if there is no instruction between
the second switch and the final IRQ. No scheduling decision is repeated. -/
theorem suffix {one : One cl tick i pc y x v}
    (two : Two one d j p t w x' v') (path : Line ⟨v',p,x',i+j,1⟩ a) :
    ∃ k, Prior cl a tick d i j k := by
  let k := a.index - (i+j)
  have eq : a.index = i+j+k := (Nat.add_sub_of_le path.order).symm
  have move : Live p x' a.pc a.cpu k := path.live
  obtain ⟨y',ref,here,_⟩ := two.point.advance move
  have saved : v' = a.restore := path.restore.symm
  subst v'
  exact ⟨k,eq,pc,y,x,v,one,p,t,w,x',two,y',move,ref,here⟩

#print axioms suffix

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
