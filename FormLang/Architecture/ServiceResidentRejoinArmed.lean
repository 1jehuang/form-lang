import FormLang.Architecture.ServiceResidentRejoinMapped
import FormLang.Architecture.ServiceResidentRejoinStack
import FormLang.Architecture.ServiceResidentRejoinTransmit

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

/-- No old receipt, CPU, reset or cleanup witness is fed to the wire interpreter. -/
theorem Link.armed (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin} (saved : Refusal.Anchor origin x) : Refusal.Armed origin pub := by
  have base := Refusal.publication saved l.work.source
  obtain ⟨_,sp,regs⟩ := l.ports r a
  exact ⟨⟨l.spills r a saved.saved,l.text r a base.text,(regs 14 (by decide)).trans base.zero⟩,
    a.code,sp.trans base.sp,pages r a⟩

#print axioms Link.armed

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
