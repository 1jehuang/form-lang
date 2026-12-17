import FormLang.Architecture.ServiceResidentRejoinReady
import FormLang.Architecture.ServiceResidentRejoinSaved
import FormLang.Architecture.ServiceResidentRejoinReply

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

theorem Link.answer (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : Answer.Ready (resumed rep t) item := by
  have initial := l.work.publish.initial
  refine ⟨?_, ((l.saved r).2 5 (by simp)).trans initial.owner, initial.small, (l.pair r).1⟩
  apply l.jump.call.text.keep
  intro a lo hi
  exact held r a (by omega) (by omega) (by omega)

#print axioms Link.answer

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
