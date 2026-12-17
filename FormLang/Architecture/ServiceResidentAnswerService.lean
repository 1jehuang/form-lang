import FormLang.Architecture.ServiceResidentAnswerLink
import FormLang.Architecture.ServiceResidentAnswerEarly
import FormLang.Architecture.ServiceResidentAnswerStage
import FormLang.Architecture.ServiceResidentAnswerAtWire
import FormLang.Architecture.ServiceResidentAnswerCommon
import FormLang.Architecture.ServiceResidentAnswerReady

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
/-- Even interrupted publications preserve the other owners' bytes and
accounts. The slot is sanitized before the final increment, not necessarily
at the first store that clears its presence flag. -/
def Isolated (ram : BootByteWalk.Bytes) (nonce : Nat) (t : Sys.KService.Bank)
    (fs : List Sys.KServiceSession.Frame) (b : XSt) (e : Entry) : Prop :=
  ∀ k u, run k (entry e.response b) = some u →
    Controller.CleanStage u.cpu ∧ Preemption.Fresh ram u.cpu ∧
    Admission.Holds t u.cpu ∧ u.cpu.m.mem 0x11b408 = nonce ∧
    (∀ i, i < 16 → i ≠ e.frame.owner → ∀ d, d < 271 →
      byte u.cpu (base i+d) = byte b (base i+d)) ∧
    (delay e.response + 678 ≤ k → Controller.Sanitized ram e fs u.cpu)

theorem Publication.safe {ram f nonce n s t fs x e y w b j v}
    (p : Publication b e v) (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (h : Controller.Sanitized ram e fs (Controller.publish b e.frame.owner)) :
    Isolated ram nonce t fs b e := by
  intro k u r
  obtain ⟨st,fresh,bank,word⟩ := p.live d h r
  exact ⟨st,fresh,bank,word,p.other r,p.early h r⟩

/-- The same indexed service from admission to the pre-send CPU. The paid
branch keeps its guest invocation and reset, including the explicit restoration
of the caller's page-table view. No transmission or ACK is assumed here. -/
def Verified (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat)
    (x : XSt) (e : Entry) : Prop :=
  ∃ n s t fs z y w b j dst v, Issue.Settled ram f nonce n s t fs x e y w b j ∧
    Transfer.Receipt ram (f n) x e z y w b j dst ∧
    (∀ q, Issue.choice x e = .run q → Reclaim.Reclaimed ram (f n) e q w dst.cpu b j ∧
      entry e.response b = ⟨0x11ea01,b⟩ ∧ (delay e.response = 6 ∨ delay e.response = 9)) ∧
    ((¬∃ q, Issue.choice x e = .run q) → entry e.response b = dst ∧ j = 0 ∧ delay e.response = 0) ∧
    Publication b e v ∧ Isolated ram nonce t fs b e ∧
    Controller.Sanitized ram e fs v ∧ Admission.Holds t v ∧
    j = ServiceResident.billed e ∧ record v = e.bytes nonce ∧ ticket v = e.ack nonce ∧
    v.m.mem 0x11b400 = e.number ∧ v.m.mem 0x11b408 = nonce

theorem verified {ram f nonce x e} (h : Reclaim.Verified ram f nonce x e) :
    Verified ram f nonce x e := by
  obtain ⟨n,s,t,fs,z,y,w,b,j,dst,d,r,res,clean,price⟩ := h
  obtain ⟨v,p⟩ := publish (ready d)
  exact ⟨n,s,t,fs,z,y,w,b,j,dst,v,d,r,fun q eq => ⟨res q eq,paid d eq⟩,skipped d r,
    p,p.safe d clean,p.sanitized clean,p.bank d.output.bank,price,p.output d⟩

#print axioms Publication.safe
#print axioms verified

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
