import FormLang.Architecture.ServiceResidentRejoinFront
import FormLang.Architecture.ServiceResidentRejoinMatches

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

theorem Link.post (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) :
    Publish.Post item rep.after (ServiceResidentPacked.clear (resumed rep t) item.frame.owner) nonce := by
  have paid := l.billed r
  obtain ⟨_, _, d⟩ := l.work.settled.projected
  have owner := l.work.settled.issue.parsed.row.owner
  have c := ServiceResidentPacked.cleared (resumed rep t) item.frame.owner owner
  refine Publish.post owner d.balance paid.serial.symm d.limit (paid.bank.transport ?_)
    (c.keep.frame _ (by decide)) ((c.keep.frame _ (by decide)).trans paid.boot)
  intro a lo hi
  exact c.keep.frame _ (by omega)

/-- Live resident projection before OUT, not a transmission claim. -/
theorem Link.wire (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) :
    Answer.record pub = item.bytes nonce ∧ Answer.ticket pub = item.ack nonce ∧
    pub.m.mem 0x11b400 = item.number ∧ pub.m.mem 0x11b408 = nonce := by
  have post := l.post r
  rw [← post.reply, ← post.ticket]
  refine And.intro ?_ (And.intro ?_ (by rw [a.memory]; exact ⟨post.number, post.nonce⟩))
  all_goals simp only [Answer.record, Answer.ticket, Publish.record, Publish.ack, Admission.account,
    a.owner, a.reply.1, a.reply.2, UInt8.ofNat_toNat, a.memory, Controller.publish]

#print axioms Link.post
#print axioms Link.wire

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
