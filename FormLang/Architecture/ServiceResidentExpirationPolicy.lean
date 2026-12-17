import FormLang.Architecture.ServiceResidentExpirationRecovery
import FormLang.Architecture.ServiceResidentExpirationCharge
import FormLang.Architecture.ServiceResidentExpirationThreshold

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
variable {f : Controller.Inputs} {nonce : Nat} {item : Entry} {rep : Resume.Report} {result : XSt}
variable {before : List ServiceResidentBus.Pulse} {replies : List Hardware.ServiceDma.Reply}
variable {job : Visit ram (f i) q rep.target.cpu out n u z next o v w}

/-- At each charged position (including the pending RET), a third request
uses the actual incoming CPU. Its cleanup is an alternative to normal
return and publication. The arithmetic is projected work, not time. -/
structure Policy (before : List ServiceResidentBus.Pulse) (replies : List Hardware.ServiceDma.Reply)
    (nonce : Nat) (item : Entry) (job : Visit ram dev q rep.target.cpu out n u z next o v w) : Prop where
  trace : Observed (rep := rep) before replies job
  atCut : ∀ {a ls rs}, Cut job a ls rs →
    Interrupt.Charge (rep := rep) job (ServiceResidentStage.cost q.code.length + (a.index+1)) a.pc a.cpu ∧
    ServiceResidentStage.cost q.code.length + (a.index+1) + (n-a.index) + 4128 = rep.service ∧
    ServiceResidentStage.cost q.code.length + (a.index+1) + 20521 ≤ 33353 ∧
    ∀ {irr : Nat → Bool}, irr 0 = true →
      ((∃ stop, Fired job a irr stop) ↔ ∃ (t d : Tick) (i j : Nat),
        events (dev.plan n) = [(i,t),(i+j,d)] ∧ i+j ≤ a.index) ∧
      ∀ {stop}, Fired job a irr stop → Shutdown ram before replies nonce item rep stop

theorem policy (act : Resume.Work ram f nonce i x item rep)
    (jump : Resume.Jump ram (f i) x item rep q out result n)
    (txt : ServiceResidentWipe.Scrub.Text (bytes x))
    (obs : Observed (rep := rep) before replies job) :
    Policy (rep := rep) before replies nonce item job := by
  refine ⟨obs, ?_⟩
  intro a ls rs cut
  obtain ⟨eq,limit⟩ := price cut jump
  exact ⟨at_charge cut,eq,limit,fun raised =>
    ⟨(trigger cut raised).trans (twice _ _), fun hit => shutdown act jump txt obs cut hit⟩⟩

#print axioms policy

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
