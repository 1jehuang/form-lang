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

theorem second (first : One cl tick i pc y x v)
    (path : Line ⟨v,pc,x,i,2⟩ h) (sw : Change cl h d l) :
    ∃ j t, h.index = i+j ∧ l = ⟨l.restore,h.pc,l.cpu,i+j,1⟩ ∧
      Two first d j h.pc t h.cpu l.cpu l.restore := by
  have offset : h.index = i + (h.index - i) := (Nat.add_sub_of_le path.order).symm
  have credit : l.credit = 1 := Nat.succ.inj (sw.debit.trans path.credit)
  obtain ⟨t, ref, before, _⟩ := first.point.advance path.live
  obtain ⟨r, after⟩ := sw.point
  rw [sw.same, offset, sw.address, credit] at after
  have eq := (ServicePilotTickCuts.unique before.matched.reference after.matched.reference).2
  have jumped := sw.switched
  rw [path.restore, credit] at jumped
  rw [← eq] at after
  refine ⟨h.index - i, t, offset, ?_, path.live, ref, jumped, after⟩
  rw [← offset, ← sw.same, ← sw.address, ← credit]

#print axioms second
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
