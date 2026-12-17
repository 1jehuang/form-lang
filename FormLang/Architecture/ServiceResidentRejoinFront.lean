import FormLang.Architecture.ServiceResidentRejoinReset
import FormLang.Architecture.ServiceResidentRejoinAnswer
import FormLang.Architecture.ServiceResidentRejoinCode
import FormLang.Architecture.ServiceResidentRejoinExterior

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
variable {ram m : Bytes} {q : Request} {u v : St}
  {c next z o out x y w t : XSt} {dev : Device} {n k pc i j p : Nat}
  {item : Entry} {rep : Resume.Report} {h : Mark}
variable {f : Controller.Inputs} {nonce : Nat} {ref : XSt}
  {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {job : Visit ram (f i) q rep.target.cpu out n u z next o v w}

/-- Only the result and publication CPUs change in a comparison of returns.
This data projection is used for the cut predicates, not as an assumed Work. -/
def updated (rep : Resume.Report) (t pub : XSt) : Resume.Report :=
  { rep with result := resumed rep t, pub := pub }

/-- Refine the exact trace from the actual post-INT machine. In particular
we do not use the earlier guest's reset path as a witness here. -/
theorem Link.live (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : Reclaim.Reset (ServiceResidentReset.prime y) t := by
  obtain ⟨obj,code⟩ := l.image r
  exact Reclaim.certified r.pre obj code r.trace

theorem Link.publish (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : ∃ pub, Answer.Publication (resumed rep t) item pub :=
  Answer.publish (l.answer r)

#print axioms Link.live
#print axioms Link.publish

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
