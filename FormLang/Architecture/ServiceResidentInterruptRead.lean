import FormLang.Architecture.ServiceResidentInterruptVisit
import FormLang.Architecture.ServiceResidentInterruptLocated
import FormLang.Architecture.ServiceResidentInterruptInactive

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
open ServicePilotTickPoint (Point Inactive)
open ServicePilotLiveDecode (Text bytes)
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotCallWarm (prime)
open ServicePilotLoadedText (decodeAt ingress)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}

theorem Located.fetch (loc : Located cl a) : ServiceResidentCalls.Fetch resident ram a.cpu := by
  apply ServiceResidentCalls.fetch resident_image loc.text
  cases loc with
  | first _ _ seg =>
    exact ServicePilotTextFetch.loaded_prefix ram cl.execution.start.entry cl.execution.run
      (cl.decoded.run.trace_iff.mp seg)
  | afterTick point =>
    exact ServicePilotTickPages.text point.matched.sync.ready point.matched.sync.valid

theorem Visit.interrupt (job : Visit ram dev q c out n u z next o v w) :
    ServiceResidentCalls.Fetch resident ram (leave w) := by
  have resumed : ∀ {k}, Sync k z w → ServiceResidentCalls.Fetch resident ram (leave w) := by
    intro k sync
    apply ServiceResidentCalls.fetch resident_image
    · exact job.last.1.1.text
    · exact ServicePilotTickPages.text (ServicePilotGprRestore.ready_withReg sync.ready _) sync.valid
  have path := job.recorded
  generalize dev.plan n = plan at path
  cases plan with
  | quiet =>
    obtain ⟨_, rfl⟩ := path
    exact job.entry.decoded.int
  | once _ _ _ =>
    obtain ⟨_,_,_,_,_,sync⟩ := path
    exact resumed sync
  | twice _ _ _ _ _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sync⟩ := path
    exact resumed sync

#print axioms Located.fetch
#print axioms Visit.interrupt
end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
