import FormLang.Architecture.ServiceResidentDeclineAdvance
import FormLang.Architecture.ServiceResidentDeclineFault
namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- At the failed row, only the completed prefix has been ingested. -/
theorem Fault.seek {h m st d i j ps lane xs} {s : S}
    (bad : Fault h m st d i s.rx j ps lane xs) (t : Text s.base.m.mem)
    (nil : Intake.Pending s.base []) (bx : s.bx = 0x3fd) (data : s.r12 = 0x3f8)
    (bp : s.bp = m) :
    ∃ c k, At st d (3+(7*lane+work ps+8*(k-i-(packets ps).length)+2))
      s.toCore 0x11e4c0 i 0 c 0x11e4d4 k 0 ∧ Slot m lane c ∧ lane < 16 ∧
      Scrub.Low.byte c.base (base lane) = 0 ∧
      c.base = mark (Intake.ingest s.base (frames ps)) m lane ∧
      c.rx = s.rx+(packets ps).length ∧ c.sp = s.sp ∧ i ≤ k ∧ Halt st k j xs ∧
      Follows d c.rx (receive xs) := by
  obtain ⟨bs,tail,ok⟩ := bad.order
  obtain ⟨k,w,halt⟩ := bad.polls
  have src := bad.input
  rw [show receive (packets ps ++ xs) = receive (packets ps) ++ receive xs from List.map_append] at src
  obtain ⟨front,rest⟩ := Enroll.split_input src
  let b : Batch := ⟨m,ps ++ (lane,bs)::tail⟩
  let start := {s.toCore with di := 0x11c103, r10 := 0x600400, r9 := 0}
  have p := init (c := s.toCore) (i := i) (cx := 0) (st := st) (d := d) t
  have cur : Cursor s.base b 0 start (ps ++ (lane,bs)::tail) := ⟨⟨t,bx,data,bp,rfl,rfl,rfl⟩,
    by rw [Enroll.initial]; exact ok.ids,ok.sizes,[],rfl,rfl⟩
  obtain ⟨c,q,a,lt,rx,sp⟩ := cur.seek (m := 16) rfl ok nil w front
  obtain ⟨fs,split,image⟩ := a.done
  have eq : frames ps = fs := List.append_cancel_right (List.map_append.symm.trans split)
  subst fs
  refine ⟨c,k,p.join q,a.toSlot,lt,?_,image,rx,sp,Nat.le_trans (Nat.le_add_right ..) (count w).1,halt,?_⟩
  · rw [image]
    exact free ok nil split lt
  · rw [rx]
    simpa [Traffic.receive_stream] using rest

#print axioms Fault.seek

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
