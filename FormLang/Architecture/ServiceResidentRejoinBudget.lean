import FormLang.Architecture.ServiceResidentRejoinDrive
import FormLang.Architecture.ServiceResidentRefusalClock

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
open Resume (writing)

/-- Reference work from mixed software return through wire completion in the
fixed 64-bit resident projection, not hardware cycles or C reachability. -/
theorem Link.budget (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (_r : Reset rep q h y t) (_a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps last} (ex : Refusal.Exchange origin pub st d j rx sent steps last) :
    let cost := 4126 + writing item + steps
    5586 ≤ cost ∧ cost ≤ 416025728 ∧
    (∀ s, last = .ack s → cost ≤ 416005200) ∧
    (∀ p, last = .post p → 25355 ≤ cost) := by
  have prefixCost := l.duration.1
  obtain ⟨lo, hi, ack, post⟩ := ex.bounds
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro s e
    have := (ack s e).2
    omega
  · intro p e
    have := (post p e).1
    omega

#print axioms Link.budget

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
