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
variable {item : Entry} {rep : Resume.Report} {result : XSt}
variable {job : Visit ram dev q rep.target.cpu out n u z next o v w}

theorem at_charge (cut : Cut job a ls rs) :
    Interrupt.Charge (rep := rep) job (ServiceResidentStage.cost q.code.length + (a.index+1)) a.pc a.cpu := by
  apply Interrupt.Charge.user
  have le : a.index ≤ n := cut.after.bounds.1
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · obtain ⟨_,line,one,step,rest,_,_⟩ := cut.step lt
    exact .invoke cut lt line one step rest
  · rw [(cut.ret eq).2]
    exact .ret

/-- User instructions and cleanup only, excluding handler cycles. -/
theorem price (cut : Cut job a ls rs) (jump : Resume.Jump ram dev x item rep q out result n) :
    ServiceResidentStage.cost q.code.length + (a.index+1) + (n-a.index) + 4128 = rep.service ∧
    ServiceResidentStage.cost q.code.length + (a.index+1) + 20521 ≤ 33353 := by
  have le : a.index ≤ n := cut.after.bounds.1
  have paid := jump.price
  have cap := (Interrupt.exact_price jump job).2.2.2.1
  omega

#print axioms at_charge
#print axioms price

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
