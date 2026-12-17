import FormLang.Architecture.ServiceResidentRejoinReuse
import FormLang.Architecture.ServiceResidentRejoinTable
import FormLang.Architecture.ServiceResidentCirculateTotal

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
open Sys.KReady.Progress (Call Fragment maskFlag)

theorem Link.drain (l : Link (f := f) (i := i) (rep := rep) pulses answers hdr.nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s))
    (before : Circulate.Boundary ram origin hdr i bank (item::tail) x)
    (pending : rep.pending = tail.map Entry.frame) {ptr}
    (small : x.r 13 < 2^16) (tbl : Scheduler.Table x ptr (Advance.remaining x item))
    {endN final cs last} (hist : Sys.KResident.History item.number rep.after tail endN final)
    (frag : Fragment 16 64 ptr (maskFlag (Advance.remaining x item)) cs last)
    (miss : last.output.regs 20 = 0)
    (order : tail.map (fun a => a.frame.owner) = cs.map Call.owner) :
    ∃ rows dst, Circulate.Chain ram origin hdr f st d item.number rep.after tail false
      (Echo.machine s) (Circulate.after s) rows dst := by
  exact Circulate.total hist (l.reuse r a ex before pending) (l.active r a ex small tbl)
    frag miss order (fun _ => rfl) f st d (Circulate.after s)

#print axioms Link.drain

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
