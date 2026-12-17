import FormLang.Architecture.ServiceResidentReclaimWhole
import FormLang.Architecture.ServiceResidentReclaimGuest
import FormLang.Architecture.ServiceResidentReclaimOrder

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open Sys.KResident (Entry)
open BootByteWalk (Bytes)
open Sys.KService (Request)
open ServiceResidentReset (prime)

/-- All three pieces share the actual guest CALL target, device, guest
return and post-scan machine. Cache preparation is still explicit. -/
def Reclaimed (ram : Bytes) (dev : Preemption.Device) (e : Entry)
    (q : Request) (w c b : XSt) (j : Nat) : Prop :=
  ∃ u z out steps result, Preemption.Invocation ram q c dev u z out steps ∧
    ServiceResidentReset.Complete q w c out result ∧ Reset (prime out) result ∧
    e.response = Guest.Low.Wrapper.response result ∧ b = ServicePilotRestoreRaw.raw result c.m.mem ∧
    j = ServiceResidentStage.cost q.code.length + (steps+3) + 4126

theorem reclaimed {ram dev e q w c b j} (obj : Object w.m.mem)
    (a : Transfer.Entered ram dev e q w c b j) : Reclaimed ram dev e q w c b j := by
  obtain ⟨u,z,out,steps,result,inv,done,r,eq,time⟩ := a.guest
  have text := guest_code (a.path.code a.text) inv done
  have object : Object (prime out).m.mem := obj.keep fun addr lt =>
    (guest_low addr lt inv).trans (a.call.below addr (by omega))
  exact ⟨u,z,out,steps,result,inv,done,certified done.pre object text done.trace,r,eq,time⟩

/-- The unpaid case still has the original no-call, zero-cost receipt. -/
def Verified (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (x : XSt) (e : Entry) : Prop :=
  ∃ n s t fs z y w b j dst, Issue.Settled ram f nonce n s t fs x e y w b j ∧
    Transfer.Receipt ram (f n) x e z y w b j dst ∧
    (∀ q, Issue.choice x e = .run q → Reclaimed ram (f n) e q w dst.cpu b j) ∧
    Controller.Sanitized ram e fs (Controller.publish b e.frame.owner) ∧
    j = ServiceResident.billed e

theorem verified {ram f nonce x e} (obj : Object x.m.mem)
    (h : Transfer.Hit ram f nonce x e) : Verified ram f nonce x e := by
  obtain ⟨n,s,t,fs,z,y,w,b,j,dst,d,r,safe,bill⟩ := h
  exact ⟨n,s,t,fs,z,y,w,b,j,dst,d,r,fun q eq =>
    reclaimed (obj.issued d) (r.invoke q eq).2,safe,bill⟩

/-- Match repeated owners by position, preserving the devices and the
entries of the actual service run. -/
theorem ordered {ram f nonce es xs} (objects : Packet.Each Present es xs)
    (hits : Packet.Each (Transfer.Hit ram f nonce) es xs) :
    Packet.Each (Verified ram f nonce) es xs := by
  induction hits with
  | nil => exact .nil
  | cons h _ ih =>
    cases objects with
    | cons obj rest => exact .cons (verified obj h) (ih rest)

#print axioms reclaimed
#print axioms verified
#print axioms ordered

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
