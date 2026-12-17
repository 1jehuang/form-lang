import FormLang.Architecture.ServiceResidentRejoinFills
import FormLang.Architecture.ServiceResidentRejoinLow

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

theorem Link.image (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : Reclaim.Object (ServiceResidentReset.prime y).m.mem ∧
    Packet.Code (ServiceResidentReset.prime y).m.mem := by
  constructor
  · obtain ⟨_,_,inv⟩ := l.jump.ran
    apply Rejoin.object l.jump.reset.object
    intro a lo hi
    exact (l.fills.off a (by
      intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega)).trans
      ((l.low a lo hi).trans (Reclaim.guest_low a hi inv).symm)
  · have hi := r.pre.hi
    rw [l.fills.regs, l.exit.returned.sp] at hi
    apply (l.jump.call.path.code l.jump.call.text).keep
    intro a lo top
    exact (l.fills.off a (by
      intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega)).trans
      ((l.exit.returned.above a (by omega)).trans (word _ _ (by unfold reserved; omega)))

#print axioms Link.image

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
