import FormLang.Architecture.ServiceResidentRejoinCarry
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

/-- Refusal through the recorded OUT in the fixed resident projection.
The probe frame concerns the memory entering the scrub. -/
theorem Link.denied (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps p}
    (ex : Refusal.Exchange origin pub st d j rx sent steps (.post p)) :
    ∃ b clean, p = .scrub b clean ∧ Roundtrip.Erased false b clean ∧
      Probes ram pulses answers (bytes (Enroll.machine b)) := by
  have frame := (l.answer_frame r a a.path.run).2
  have exterior := Fence.exchange ex
  cases ex with
  | short _ recov | refused _ _ recov =>
    exact ⟨_, _, rfl, Roundtrip.erased (recov.cleanup (fun _ => none)),
      frame.also (Fence.Outside.byte exterior)⟩

#print axioms Link.denied

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
