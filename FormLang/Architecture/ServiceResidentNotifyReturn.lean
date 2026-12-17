import FormLang.Architecture.ServiceResidentNotifyRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open ServiceResidentWipe

/-- Direct NEXT failure enters the resident return without a jump prefix. -/
structure Recovery (origin : XSt) (st d : Status) (s v : S) : Prop where
  body : Mask.Trail st d 9 s v
  saved : Mask.Returned origin v
  mem : v.base.m.mem = s.base.m.mem
  reads : v.reads = s.reads
  rx : v.rx = s.rx
  sent : v.sent = s.sent
  map : ServiceResidentBus.Certified (machine v) 0x1003da false 20523
  text : Mask.Text s.base.m.mem
  pc : s.pc = 0x11e450

theorem recover {origin : XSt} {s : S} (a : Refusal.Armed origin s.base)
    (sp : s.sp = 0x11af90) (pc : s.pc = 0x11e450) (cx : s.cx = 0) (st d : Status) :
    ∃ v, Recovery origin st d s v := by
  have compat : point s.toCore 0x11e450 s.reads s.ax 0 s.dx s.zf s.cf = s := by
    rw [← pc, ← cx]; rfl
  obtain ⟨v,path,retpc,stack,ax,mem,reads,rx,sent,regs⟩ :=
    Mask.ret (st := st) (d := d) (c := s.toCore) (i := s.reads) (ax := s.ax) (dx := s.dx)
      (z := s.zf) (f := s.cf) (Refusal.mask_text a.code) sp a.saved
  rw [compat] at path
  refine ⟨v,path,⟨retpc,stack,ax,regs⟩,mem,reads,rx,sent,ServiceResidentBus.certify ?_,
    Refusal.mask_text a.code,pc⟩
  refine ⟨Scrub.ret_link (w := machine v) (clean := false) ?_ ax, ?_⟩
  · exact a.text.move (fun p _ => congrFun mem p)
  · change ServiceResidentPages.Ready resident (Prime.image v.base.m.mem)
    rw [mem]; exact a.pages

theorem Recovery.cleanup {origin st d s v} (a : Recovery origin st d s v)
    (irq : Mask.Supply) : Done.End origin st d irq s 9 v false :=
  Submit.failed_end a.body a.saved a.map irq

#print axioms Recovery
#print axioms recover
#print axioms Recovery.cleanup

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
