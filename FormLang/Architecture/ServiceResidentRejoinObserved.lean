import FormLang.Architecture.ServiceResidentRejoinCuts
import FormLang.Architecture.ServiceResidentRejoinAnswerFrame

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
open Resume (Quiet returned writing stop OnReset OnAnswer)
variable {origin : XSt} {ie : Bool} {st data : ServicePilotWirePoll.Status} {irq : Mask.Supply}
  {io : Repeat.Channels} {ph : Resume.Phase}

/-- Actual CPU at a cut. In particular the last reset tick exposes the raw
view; it is not sufficient to check the preceding translated machine. -/
def visible : Resume.Phase → Option XSt
  | .reset _ _ s | .answer _ s => some s.cpu
  | _ => none

theorem Link.observed (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    (run : Resume.drive origin ie st data irq k (returned io rep.target.cpu y) = some ph) :
    ∃ c, visible ph = some c ∧ Outside h.cpu c ∧ Probes ram pulses answers (bytes c) := by
  suffices ∃ c, visible ph = some c ∧ Outside y c by
    obtain ⟨c,atCut,ext⟩ := this
    exact ⟨c,atCut,l.exit.frame.trans ext,l.exit.probes.also ext.byte⟩
  rcases (l.cuts r a run).2.1 with ⟨_,s,rfl,drive,_⟩ | ⟨j,_,s,rfl,path,_⟩
  · have ext := (l.reset_frame r drive).1
    unfold Resume.finish
    split
    · exact ⟨_,rfl,ext.trans (raw_outside rep.target.cpu s.cpu)⟩
    · exact ⟨_,rfl,ext⟩
  · exact ⟨_,rfl,(l.answer_frame r a (k := j) path).1⟩

#print axioms Link.observed

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
