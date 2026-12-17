import FormLang.Architecture.ServiceResidentRefillDefs
import FormLang.Architecture.ServiceResidentRefillReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
open Submit
open ServiceResidentPacked (base)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
/-- Rejection from a live intake in the fixed 64-bit resident projection. -/
theorem Start.abort {ps lane xs} (p : Start ram origin h i count bank s)
    (bad : Submit.Fault h s.bp u w s.reads s.rx j ps lane xs) :
    ∃ k y v, Submit.Rejected ram origin h u w s k y v ∧ y.reads = j ∧
      y.base = Submit.incomplete s.base s.bp ps lane xs := by
  have nil : Intake.Pending s.base [] := p.live.pending.transport fun _ _ _ => rfl
  obtain ⟨c,i,front,slot,lt,empty,img,rx,sp,le,halt,src⟩ := bad.seek p.text nil p.status p.port rfl
  obtain ⟨core,n,price,move,wb,wr,wsp⟩ := halt.branch slot lt empty src
  obtain ⟨ax,dx,z,f,path⟩ := (front.join move) s.ax s.dx s.zf s.cf
  let y := point core 0x11e450 j ax 0 dx z f
  have first : point s.toCore 0x11e4c0 s.reads s.ax 0 s.dx s.zf s.cf = s := by
    rw [← p.pc, ← p.zero]; rfl
  rw [first] at path
  have stack : y.sp = 0x11af90 := wsp.trans (sp.trans p.live.sp)
  obtain ⟨v,tr,out,mem,reads,got,sent,map⟩ := p.returned path rfl stack rfl
  have im : y.base = incomplete s.base s.bp ps lane xs := wb.trans (by rw [img]; rfl)
  obtain ⟨later,sz,_⟩ := halt.bound
  have tag : Scrub.Low.byte y.base (base lane) = 0 := by
    rw [im, (untouched lt sz).2 lane lt |>.1, ← img, empty]
  have cursor : y.rx = s.rx+(packets ps ++ xs).length := by
    change core.rx = _
    rw [wr, rx, List.length_append, Nat.add_assoc]
  refine ⟨_,y,v,⟨window path (.inl rfl),rfl,stack,rfl,⟨ps,lane,xs,bad,lt,sz,im,cursor,tag⟩,
    (run_effect path.run).2.2.1,?_,tr,out,mem,⟨reads,got,sent⟩,failed_end tr out map⟩,rfl,im⟩
  obtain ⟨_,polls,_,work⟩ := bad.bound
  omega

#print axioms Start.abort
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
