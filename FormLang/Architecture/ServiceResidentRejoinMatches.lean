import FormLang.Architecture.ServiceResidentRejoinReady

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

theorem Link.same (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Nat) (lo : 0x11b020 ≤ a) (hi : a < 0x800000)
    (away : a < 0x11b900 ∨ 0x11c100 ≤ a) : (resumed rep t).m.mem a = rep.result.m.mem a := by
  rw [held r a lo hi away, l.jump.restored, l.jump.complete.frame a lo away]

theorem Link.billed (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : ServiceResident.Debit nonce rep.after item (resumed rep t) := by
  have paid := Expiration.debit l.work l.jump
  have owner := l.work.settled.issue.parsed.row.owner
  have keep (a : Nat) (lo : 0x11b020 ≤ a) (hi : a < 0x11b900) :
      (resumed rep t).m.mem a = rep.target.cpu.m.mem a :=
    (held r a lo (by omega) (.inl hi)).trans (l.jump.call.call.frame a lo (.inl hi)).symm
  have bank : Admission.Holds rep.after (resumed rep t) :=
    paid.bank.transport fun a lo hi => keep a (by omega) hi
  exact ⟨bank, (bank _ owner).trans ((paid.bank _ owner).symm.trans paid.owner),
    by rw [keep _ (by decide) (by decide), paid.serial],
    (keep _ (by decide) (by decide)).trans paid.boot⟩

#print axioms Link.same
#print axioms Link.billed

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
