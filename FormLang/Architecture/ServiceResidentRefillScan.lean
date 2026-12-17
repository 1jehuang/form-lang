import FormLang.Architecture.ServiceResidentRefillDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
open Submit
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}

/-- Scan the current resident memory. Header validity only supplies packet syntax. -/
theorem Start.scan (p : Start ram origin h i count bank s)
    (rows : Submit.ReadyRows h s.bp u w s.reads s.rx j b) : ∃ y v, Scan s u w b j y v := by
  obtain ⟨ok,mask,walk,src⟩ := rows
  have nil : Intake.Pending s.base [] := p.live.pending.transport fun _ _ _ => rfl
  let start := {s.toCore with di := 0x11c103, r10 := 0x600400, r9 := 0}
  have setup := init (c := s.toCore) (i := s.reads) (cx := 0) (st := u) (d := w) p.text
  have cur : Cursor s.base b 0 start b.packets := ⟨⟨p.text,p.status,p.port,mask.symm,rfl,rfl,rfl⟩,
    by rw [Enroll.initial]; exact ok.ids,ok.sizes,[],rfl,rfl⟩
  obtain ⟨callCore,q,eq,rx,sp,text⟩ := cur.scan (k := 16) rfl ok nil walk src
  obtain ⟨ax,dx,z,f,scan⟩ := (setup.join q) s.ax s.dx s.zf s.cf
  have first : point s.toCore 0x11e4c0 s.reads s.ax 0 s.dx s.zf s.cf = s := by
    rw [← p.pc,← p.zero]; rfl
  rw [first] at scan
  have stack : callCore.sp = 0x11af90 := sp.trans p.live.sp
  obtain ⟨before,after⟩ := call (st := u) (d := w) text stack j ax dx z f
  have front := scan.join before
  let y := point (Submit.saved callCore) 0x11e541 j ax 0 dx z f
  let v := point (pushed callCore) 0x11ec40 j ax 0 dx z f
  have len : 3+(7*16+work b.packets+8*(j-s.reads-(packets b.packets).length))+1 =
      price b s.reads j-3 := by unfold price; omega
  rw [len] at front
  have tr := front.join after
  rw [show price b s.reads j-3+3 = price b s.reads j by unfold price; omega] at tr
  refine ⟨y,v,window tr (.inr rfl),front,after,⟨callCore,ax,dx,z,f,stack,rfl,rfl⟩,
    ⟨rfl,rfl,stored callCore⟩,⟨rfl,rx,(run_effect tr.run).2.2.1⟩,?_,sp,?_⟩
  · change callCore.base.m.mem = _
    rw [eq,full_mem s ok.maskFits]
  · change callCore.base.r 13 = _
    rw [eq,full_reg s b (p.mask.trans mask.symm)]

#print axioms Start.scan
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
