import FormLang.Architecture.ServiceResidentPacketOrigin
import FormLang.Architecture.ServiceResidentPacketRoute
import FormLang.Architecture.ServiceResidentPacketChain
import FormLang.Architecture.ServiceResidentPacketDecoded
import FormLang.Architecture.ServiceResidentPacketReject
import FormLang.Architecture.ServiceResidentPacketIsolation

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
open Sys.KResident hiding Bytes

/-- Per occurrence, not merely per owner or packet. Both the instruction
state and the projected service are tied to the post-clear machine x. -/
structure Checked (x y : XSt) (e : Entry) : Prop where
  row : Admission.Row x e.frame
  seq : x.m.mem 0x11b400 < 2^64-1
  index : x.r 5 = e.frame.owner
  result : Result x y e.frame.owner
  price : ticks x e.frame.owner = charge e.frame
  dest : target x e.frame.owner = if e.frame.decode.isNone then 0x11e805 else 0x11e63a
  loaded : ∀ {q}, e.frame.decode = some q →
    Loaded x y e.frame.owner ∧ q.owner = y.r 2 ∧ q.epoch = Admission.little 8 y (y.r 1) 8 ∧
    q.input = octet x (data e.frame.owner + 9) ∧
    q.code = Admission.read y (y.r 1+12) (y.r 11) ∧ q.cancel = (y.r 8 == 1) ∧
    q.code.length = y.r 11
  refused : e.frame.decode = none → Admission.choose x e.frame.owner = .reject ∧
    e.response = .rejected ∧ ServiceResidentCalls.work e = none

variable {ram f nonce x y e}

theorem Origin.checked (a : Origin ram f nonce x e) : ∃ y, Checked x y e := by
  obtain ⟨n,s,t,fs,v,k,d⟩ := a.served
  obtain ⟨row,idx,mem,lt⟩ := input d
  have seq : x.m.mem 0x11b400 < 2^64-1 := mem.symm ▸ lt
  obtain ⟨y,r⟩ := route a.code.text row.owner idx (by omega)
  obtain ⟨time,pc⟩ := charged row seq
  refine ⟨y,row,seq,idx,r,time,pc,fun ok => decoded row seq r ok,?_⟩
  intro bad
  obtain ⟨choice,out,idle,_⟩ := rejected d bad
  exact ⟨choice,out,idle⟩

/-- Observable first destination and exact step count from the scheduler
return. No owner assumptions on an unread or future packet are needed. -/
theorem Checked.run {z} (r : Checked x y e) (g : Gate.Accepted z x e.frame.owner) :
    drive (17 + charge e.frame) (Gate.entry z) =
      some ⟨if e.frame.decode.isNone then 0x11e805 else 0x11e63a,y⟩ := by
  rw [← r.price,← r.dest]
  exact r.result.chain g

#print axioms Checked
#print axioms Origin.checked
#print axioms Checked.run

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
