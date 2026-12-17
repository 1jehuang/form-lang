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

variable {ram : Bytes} {q : Request} {x out result : XSt} {i n nonce : Nat}
  {f : Controller.Inputs} {item : Entry} {rep : Resume.Report}

theorem staged (act : Resume.Work ram f nonce i x item rep)
    (jump : Resume.Jump ram (f i) x item rep q out result n)
    (code : ServiceResidentWipe.Scrub.Text (bytes x)) :
    ServiceResidentWipe.Scrub.Text (bytes rep.target.cpu) := by
  apply code.move
  intro u loc
  unfold ServiceResidentWipe.Scrub.Site at loc
  have issue := act.settled.issue
  refine Eq.trans ?_ ((issue.mirror u (by omega) (by omega)).trans
    (Admission.frame x issue.parsed.row.owner u (by omega)))
  rcases loc with lo | hi
  · exact jump.call.call.below u (by omega)
  · exact jump.call.call.frame u (by omega) (by omega)

#print axioms staged
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
