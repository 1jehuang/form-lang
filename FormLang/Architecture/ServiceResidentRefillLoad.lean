import FormLang.Architecture.ServiceResidentRefillScan
import FormLang.Architecture.ServiceResidentRefillTable
import FormLang.Architecture.ServiceResidentRefillCarry

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
/-- Use the CPU at the actual nonempty branch. The current row determines
the ring origin, the post-service balances and the serial. -/
theorem start (p : Permit.Accepted r h.enabled u w irq k s) :
    Start ram origin h e.frame.owner e.number bank s := by
  obtain ⟨pc,cx,bx,dx,bp,mask,en,_,text,saved⟩ := p.registers
  obtain ⟨live,ring,clean,_⟩ := p.state
  obtain ⟨code,wipe⟩ := carried p
  exact ⟨live,ring,r.visit.ticket.owner,clean,saved,wipe,code,text,pc,cx,bx,dx,en,
    bp.symm ▸ p.nonempty,by rw [bp]; exact Mask.small _ _,
    by rw [bp]; exact p.subset,mask.trans bp.symm⟩

/-- In `ReadyRows` the header-start validity check is for outer packet
syntax only. Activation uses the actual live bank, serial and cursor;
this does not assert room to charge the next request. -/
theorem Start.load (p : Start ram origin h i count bank s) (input : Submit.ReadyRows h s.bp u w s.reads s.rx j b) :
    ∃ y v, Loaded ram origin h i count bank s u w b j y v := by
  obtain ⟨y,v,path⟩ := p.scan input
  obtain ⟨rows,active,timer⟩ := intake input.1 p.live p.ring
  have sp : (machine y).r RSP = (Controller.intake (machine s) b).r RSP :=
    path.sp.trans (p.live.sp.trans rows.sp.symm)
  have mem (a : Nat) := congrFun path.image a
  exact ⟨y,v,p,input,path,rows.transport ⟨sp,fun a _ _ => mem a⟩,
    ⟨active.toTable.transport (fun a _ => mem a),path.mask⟩,(mem 0x117018).trans timer⟩

#print axioms start
#print axioms Start.load

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
