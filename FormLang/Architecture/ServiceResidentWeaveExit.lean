import FormLang.Architecture.ServiceResidentWeaveCompletion
import FormLang.Architecture.ServiceResidentWeavePaidReturn
import FormLang.Architecture.ServiceResidentWeavePaid

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)
open ServicePilotNormal (guest)
open ServicePilotRetirement (Endpoint Completed)
open ServiceResidentWipe.Scrub (Text)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {nonce : Nat} {item : Sys.KResident.Entry} {rep : Resume.Report} {stop : XSt}
  {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- The comparison frame records the actual exterior at software interrupt
delivery. No overlay is applied to the delivered machine or the result. -/
structure Exit (ram : Bytes) (before : List ServiceResidentBus.Pulse)
    (replies : List Hardware.ServiceDma.Reply) (nonce : Nat) (item : Sys.KResident.Entry)
    (job : Visit ram dev q rep.target.cpu out n u z next o v w) (h : Mark) (y : XSt) : Prop where
  atRet : h.index = n
  endpoint : Endpoint resident q (put (bytes h.cpu) (guest resident rep.target.cpu u)) h.cpu
  done : Completed resident q (put (bytes h.cpu) (guest resident rep.target.cpu u))
    h.cpu h.restore (bytes h.cpu) dev.setup.gf y
  target : ∃ t, XSteps Scrub.reset 0 (ServicePilotReset.enter (ServicePilotResetHits.prime
    (ServicePilotRetirement.callee resident (bytes h.cpu) h.restore h.cpu dev.setup.gf))) 28 t 11283 ∧
    ServicePilotReturn.finish resident t = some (rep.target.cpu.m.mem (rep.target.cpu.r RSP),y)
  returned : ServicePilotNormal.Result q (put (bytes h.cpu) rep.target.cpu) y
  agrees : y.r 0 = out.r 0 ∧ y.r 2 = out.r 2
  debit : ServiceResident.Debit nonce rep.after item y
  code : Text (bytes y)
  frame : Outside h.cpu y
  probes : Probes ram before replies (bytes y)

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
