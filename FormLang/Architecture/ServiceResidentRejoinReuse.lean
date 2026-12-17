import FormLang.Architecture.ServiceResidentRejoinClock
import FormLang.Architecture.ServiceResidentRejoinCursors
import FormLang.Architecture.ServiceResidentRejoinArmed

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
variable {hdr : Sys.KResident.Header} {bank : Bank} {tail : List Entry}

/-- The normal admission boundary holds on *this* ACK's machine. It carries
the real remaining batch, residual fuel, epoch and monotone call count. -/
theorem Link.reuse (l : Link (f := f) (i := i) (rep := rep) pulses answers hdr.nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s))
    (before : Circulate.Boundary ram origin hdr i bank (item::tail) x)
    (pending : rep.pending = tail.map Entry.frame) :
    Circulate.Boundary ram origin hdr item.number rep.after tail (Echo.machine s) := by
  have live := l.accepted r a ex
  rw [pending] at live
  have arm := l.armed r a before.armed.toAnchor
  have armed : Refusal.Armed origin (Echo.machine s) := by
    cases ex with
    | accepted tx rx => exact (arm.tx tx.path).rx rx
  obtain ⟨flag,ports,stage⟩ := l.enabled r a ex
  obtain ⟨low,idle,_⟩ := l.cursors r a ex
  obtain ⟨_,lit,mark,_⟩ := l.work.keep before.object before.literal before.marker before.inactive
  obtain ⟨obj,inactive,_⟩ := l.pool r a
  obtain ⟨literal,marker⟩ := l.literals r a lit mark
  obtain ⟨_,_,d⟩ := l.work.settled.projected
  exact ⟨live,armed,stage,l.words r a ex before.words,flag.trans before.enabled,ports,
    obj.keep low,literal.keep low,marker.keep (low _ (by decide)),idle.trans inactive,
    (l.timer r a ex before.metered).2,d.limit⟩

#print axioms Link.reuse

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
