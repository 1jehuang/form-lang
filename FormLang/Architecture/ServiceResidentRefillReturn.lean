import FormLang.Architecture.ServiceResidentRefillDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
open ServiceResidentWipe ServiceResidentBus

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}

/-- Fixed 64-bit refusal return from the current intake state. -/
theorem Start.returned (p : Start ram origin h i count bank s) (path : Submit.Trail u w k s y)
    (pc : y.pc = 0x11e450) (sp : y.sp = 0x11af90) (zero : y.cx = 0) :
    ∃ v, Mask.Trail u w 9 y v ∧ Mask.Returned origin v ∧ v.base.m.mem = y.base.m.mem ∧
      v.reads = y.reads ∧ v.rx = y.rx ∧ v.sent = y.sent ∧
      ServiceResidentBus.Certified (machine v) 0x1003da false 20523 := by
  have text := Submit.keep_mask (Refusal.mask_text p.code) path
  have start : point y.toCore 0x11e450 y.reads y.ax 0 y.dx y.zf y.cf = y := by
    rw [← pc, ← zero]; rfl
  obtain ⟨v, trail, addr, stack, zero, mem, reads, rx, sent, regs⟩ :=
    Mask.ret (st := u) (d := w) (c := y.toCore) (i := y.reads) (ax := y.ax)
      (dx := y.dx) (z := y.zf) (f := y.cf) text sp (x := origin)
      (p.saved.transport fun a lo hi => path.keep a (by unfold Submit.Away; omega))
  rw [start] at trail
  refine ⟨v, trail, ⟨addr, stack, zero, regs⟩, mem, reads, rx, sent, ServiceResidentBus.certify ?_⟩
  refine ⟨Scrub.ret_link (w := machine v) (clean := false) ?_ zero, ?_⟩
  · apply p.wipe.move
    intro a ha
    unfold Scrub.Site at ha
    exact (congrFun mem a).trans (path.keep a (by unfold Submit.Away; omega))
  · apply ready_frame (Controller.source_ready p.live.ready.source)
    intro p off
    unfold Written Scanned at off
    change Prime.image v.base.m.mem p = Prime.image s.base.m.mem p
    unfold Prime.image
    rw [mem, path.keep _ (by unfold Submit.Away; omega)]

#print axioms Start.returned
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
