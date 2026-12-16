import FormLang.Architecture.ServiceResidentPacketHistory

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
open Sys.KResident hiding Bytes
open Enroll (machine)

/-- Take the first guard return from the reviewed execution, preserving the
native post-RET CPU. The first total includes the native probe, RET, guard
and parser. It excludes the probe CALL itself and all service work. -/
def First (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (h : Header) (b : Batch)
    (y v : Enroll.S) : Prop :=
  ∃ e tail c w m r j src dst out l u, (play h.start b).entries = e::tail ∧
    Scheduler.Pick (machine y) w b.mask c ∧ c.owner = e.frame.owner ∧
    c.probes = e.frame.owner+1 ∧
    Sys.KReady.X64.Native (Submit.translated (machine y) (machine v)) r m
      c.cost (22+16*c.probes) ∧ r.m.mem (r.r RSP) = 0x11e550 ∧
    Gate.Accepted (exec1 .ret r) w e.frame.owner ∧
    Controller.Delivery ram f h.nonce j src dst (tail.map Entry.frame) w e out l ∧
    Checked w u e ∧ Code u.m.mem ∧
    drive (17 + charge e.frame) (Gate.entry (exec1 .ret r)) =
      some ⟨if e.frame.decode.isNone then 0x11e805 else 0x11e63a,u⟩ ∧
    22+16*c.probes + 1 + (17+charge e.frame) = 56+16*e.frame.owner + charge e.frame ∧
    71 ≤ 56+16*e.frame.owner + charge e.frame ∧ 56+16*e.frame.owner + charge e.frame ≤ 323

theorem first {ram f h b y v} (c : Code (machine y).m.mem)
    (head : ∃ e tail p w m r j src dst out l, (play h.start b).entries = e::tail ∧
      Scheduler.Pick (machine y) w b.mask p ∧ p.owner = e.frame.owner ∧
      p.probes = e.frame.owner+1 ∧ 56 ≤ 40+16*p.probes ∧ 40+16*p.probes ≤ 296 ∧
      Sys.KReady.X64.Native (Submit.translated (machine y) (machine v)) r m
        p.cost (22+16*p.probes) ∧ r.m.mem (r.r RSP) = 0x11e550 ∧
      Gate.Accepted (exec1 .ret r) w e.frame.owner ∧
      Controller.Delivery ram f h.nonce j src dst (tail.map Entry.frame) w e out l) :
    First ram f h b y v := by
  obtain ⟨e,tail,p,w,m,r,j,src,dst,out,l,eq,pick,own,distance,lo,hi,native,slot,ok,d⟩ := head
  have code := c.frame pick.frame
  have a : Origin ram f h.nonce w e := ⟨code,⟨_,ok⟩,⟨_,_,_,_,_,_,d⟩⟩
  obtain ⟨u,q⟩ := a.checked
  have fr : Frame w u := q.result.path.frame
  have price : 15 ≤ charge e.frame ∧ charge e.frame ≤ 27 := by
    simpa [bill] using bounds [e]
  exact ⟨e,tail,p,w,m,r,j,src,dst,out,l,u,eq,pick,own,distance,native,slot,ok,d,q,
    fr.mem.symm ▸ code,q.run ok,by omega,by omega,by omega⟩

#print axioms First
#print axioms first

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
