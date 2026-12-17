import FormLang.Architecture.ServiceResidentRejoinFront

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
variable {pub : XSt}

theorem Link.answer_frame (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) {s : Gate.S}
    (cut : Answer.run k (Answer.entry item.response (resumed rep t)) = some s) :
    Outside y s.cpu ∧ Probes ram pulses answers (bytes s.cpu) := by
  have ext : Outside y s.cpu := by
    apply (l.outside r).1.trans
    intro p off
    unfold reserved at off
    exact (a.stable cut).2.2 p (by omega) (by omega)
  exact ⟨ext, l.exit.probes.also ext.byte⟩

theorem Link.table (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) :
    ∀ p, p < 0x11b020 → pub.m.mem p = (resumed rep t).m.mem p := by
  intro p hp
  exact (a.stable a.path.run).2.2 p (by omega) (by omega)

#print axioms Link.answer_frame
#print axioms Link.table

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
