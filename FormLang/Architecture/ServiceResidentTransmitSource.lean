import FormLang.Architecture.ServiceResidentTransmitOutcome
import FormLang.Architecture.ServiceResidentTransmitTimeline

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)

/-- The CPU, account bank and remaining frames come from the very same
publication. Neither the record, code window nor UART state is reinstalled. -/
structure Source (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat)
    (x : XSt) (e : Entry) (v : XSt) (bank : Bank) (fs : List Frame) : Prop where
  path : ∃ n s z y w b j dst, Issue.Settled ram f nonce n s bank fs x e y w b j ∧
    Transfer.Receipt ram (f n) x e z y w b j dst ∧
    (∀ q, Issue.choice x e = .run q → Reclaim.Reclaimed ram (f n) e q w dst.cpu b j) ∧
    ((¬∃ q, Issue.choice x e = .run q) → Answer.entry e.response b = dst ∧ j = 0) ∧
    Answer.Publication b e v ∧ Answer.Isolated ram nonce bank fs b e ∧ j = ServiceResident.billed e
  clean : Controller.Sanitized ram e fs v
  accounts : Admission.Holds bank v
  live : Ports v
  code : Code v.m.mem
  owner : v.r 5 = e.frame.owner
  small : v.r 5 < 16
  record : Answer.record v = e.bytes nonce
  ticket : Answer.ticket v = e.ack nonce
  number : v.m.mem 0x11b400 = e.number
  session : v.m.mem 0x11b408 = nonce

theorem source {ram f nonce x e} (a : Answer.Verified ram f nonce x e) (p : Ports x) :
    ∃ v bank fs, Source ram f nonce x e v bank fs := by
  obtain ⟨n,s,t,fs,z,y,w,b,j,dst,v,d,r,paid,skip,pub,safe,clean,holds,price,recEq,tk,num,sess⟩ := a
  exact ⟨v,t,fs,⟨n,s,z,y,w,b,j,dst,d,r,fun q h => (paid q h).1,
      fun h => ⟨(skip h).1,(skip h).2.1⟩,pub,safe,price⟩,clean,holds,publish (settled p d) pub,
    pub.code,pub.owner,pub.owner.symm ▸ pub.initial.small,recEq,tk,num,sess⟩

variable {ram f nonce x e v bank fs}

/-- Every status stream, including permanent quiet or immediate error, has
a first terminal response attempt. No UART fairness premise is used. -/
theorem Source.total (s : Source ram f nonce x e v bank fs)
    (st : Status) (i : Nat) (out : List UInt8) :
    ∃ j ok ops t, Outcome v st i out j ok ops t :=
  Transmit.total s.code s.small s.live st i out

theorem Source.preserves (s : Source ram f nonce x e v bank fs)
    {st i out k u} (r : Trail st k (initial v i out) u) :
    Controller.Sanitized ram e fs (machine u) ∧ Admission.Holds bank (machine u) ∧
    Answer.ticket (machine u) = e.ack nonce ∧ Ports (machine u) ∧
    (machine u).r 5 = e.frame.owner ∧ (machine u).m.mem = v.m.mem := by
  obtain ⟨c,a,t,p,o⟩ := r.clean s.clean s.accounts s.live
  have mem := r.frame.2.2.1
  rw [initial_machine] at mem
  exact ⟨c,a,t.trans s.ticket,p,o.trans s.owner,mem⟩

#print axioms source
#print axioms Source.total
#print axioms Source.preserves

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
