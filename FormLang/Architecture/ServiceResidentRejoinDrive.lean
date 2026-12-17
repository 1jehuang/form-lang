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
open Resume (Quiet returned stop writing)

theorem Link.restore (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (io : Repeat.Channels) :
    Quiet 4126 (returned io rep.target.cpu y)
      (.answer io (Answer.entry item.response (resumed rep t))) := by
  rw [(l.pair r).2]
  intro origin ie st input irq
  exact Resume.drive_reset (io := io) (old := rep.target.cpu.m.mem) (l.live r).path.drive

/-- A single measured continuation of the real return, ending at the first
pre-transmit instruction. Status and receive tapes are arbitrary. -/
theorem Link.quiet (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) (io : Repeat.Channels) :
    Quiet (4126 + writing item) (returned io rep.target.cpu y)
      (stop io (updated rep t pub)) := by
  intro origin ie st input irq
  exact Resume.link (l.restore r io origin ie st input irq) (Resume.answer a.path.run)

theorem Link.duration (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y) :
    (4126 + writing item = 4813 ∨ 4126 + writing item = 4816) ∧
    rep.service + writing item = Resume.bill item ∧ Resume.bill item ≤ 30507 := by
  obtain ⟨eq,bound,_,paid⟩ := l.work.limits
  have delay := (paid q l.jump.paid).2
  unfold Resume.bill writing
  omega

#print axioms Link.restore
#print axioms Link.quiet
#print axioms Link.duration

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
