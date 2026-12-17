import FormLang.Architecture.ServiceResidentRefusalDefs
import FormLang.Architecture.ServiceResidentRefusalPack
import FormLang.Architecture.ServiceResidentRefusalText
import FormLang.Architecture.ServiceResidentDeclineReset

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Enroll (machine point)
open ServiceResident.Abort (fail)

/-- The return uses the actual failure registers and RAM. It restores the
callee from the original CALL, but does not rewind the wire or the ledger. -/
structure Recovery (origin x : XSt) (st d : Status) (i r : Nat) (out : List UInt8)
    (v : Enroll.S) : Prop where
  edge : Reclaim.Trail 2 ⟨0x11e77c,x⟩ ⟨0x11e450,fail x⟩
  body : Mask.Trail st d 9 (entry (fail x) i r out) v
  saved : Mask.Returned origin v
  mem : v.base.m.mem = x.m.mem
  reads : v.reads = i
  rx : v.rx = r
  sent : v.sent = out
  map : ServiceResidentBus.Certified (machine v) 0x1003da false 20523

theorem Armed.recover {origin x} (a : Armed origin x) (st d : Status) (i r : Nat)
    (out : List UInt8) : ∃ v, Recovery origin x st d i r out v := by
  let s := entry (fail x) i r out
  have zero : s.cx = 0 := by
    change x.r 14 % 2^32 = 0
    rw [a.zero]
  have compat : point s.toCore 0x11e450 i s.ax 0 s.dx s.zf s.cf = s := by
    rw [← zero]; rfl
  obtain ⟨v,path,pc,stack,ax,mem,reads,rx,sent,regs⟩ :=
    Mask.ret (st := st) (d := d) (c := s.toCore) (i := i) (ax := s.ax) (dx := s.dx)
      (z := s.zf) (f := s.cf) (mask_text a.code) a.sp (x := origin)
      (a.saved.transport fun _ _ _ => rfl)
  rw [compat] at path
  change v.base.m.mem = x.m.mem at mem
  refine ⟨v,jump a.code,path,⟨pc,stack,ax,regs⟩,mem,reads,rx,sent,ServiceResidentBus.certify ?_⟩
  refine ⟨Scrub.ret_link (w := machine v) (clean := false) ?_ ax, ?_⟩
  · exact a.text.move (fun p _ => congrFun mem p)
  · change ServiceResidentPages.Ready resident (Prime.image v.base.m.mem)
    rw [mem]; exact a.pages

theorem Recovery.cleanup {origin x st d i r out v} (a : Recovery origin x st d i r out v)
    (irq : Mask.Supply) : Done.End origin st d irq (entry (fail x) i r out) 9 v false :=
  Submit.failed_end a.body a.saved a.map irq

#print axioms Recovery
#print axioms Armed.recover
#print axioms Recovery.cleanup

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
