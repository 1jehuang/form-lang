import FormLang.Architecture.ServiceResidentRejoinFills
import FormLang.Architecture.ServiceResidentRejoinTables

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

theorem Link.outside (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) :
    Outside y (resumed rep t) ∧ Probes ram pulses answers (bytes (resumed rep t)) := by
  have frame : Outside y t := by
    intro p off
    unfold reserved at off
    have lo := r.post.stack.lo
    have hi := r.post.stack.hi
    refine (r.post.frame p (by unfold ServiceResidentReset.Written; omega)).trans (l.fills.off p ?_)
    intro table
    cases table <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  have ext : Outside y (resumed rep t) := frame.trans (raw_outside rep.target.cpu t)
  exact ⟨ext, l.exit.probes.also ext.byte⟩

#print axioms Link.outside

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
