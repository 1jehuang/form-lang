import FormLang.Architecture.ServiceResidentSubmitOpening
import FormLang.Architecture.ServiceResidentSubmitProtected
import FormLang.Architecture.ServiceResidentMaskReturn
import FormLang.Architecture.ServiceResidentMaskCertified

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus

/-- The fixed 64-bit refusal epilogue runs directly on the failed submit state. -/
theorem return_failed {ram x h s st d n t} (a : Enroll.Prepared ram x h s)
    (code : Mask.Text s.base.m.mem) (tr : Trail st d n s t) (pc : t.pc = 0x11e450)
    (sp : t.sp = 0x11af90) (cx : t.cx = 0) :
    ∃ v, Mask.Trail st d 9 t v ∧ Mask.Returned x v ∧ v.base.m.mem = t.base.m.mem ∧
      v.reads = t.reads ∧ v.rx = t.rx ∧ v.sent = t.sent ∧
      ServiceResidentBus.Certified (machine v) 0x1003da false 20523 := by
  have block (p n : Nat) (lo : 0x11e428 ≤ p) (hi : p+n ≤ 0x11e4c0) :
      ServiceLoader.block (Prime.image t.base.m.mem) p n =
        ServiceLoader.block (Prime.image s.base.m.mem) p n := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [tr.keep _ (by unfold Away; omega)]
  have text : Mask.Text t.base.m.mem :=
    ⟨(block _ _ (by decide) (by decide)).trans code.poll,
     (block _ _ (by decide) (by decide)).trans code.exit,
     (block _ _ (by decide) (by decide)).trans code.read,
     (block _ _ (by decide) (by decide)).trans code.guard⟩
  obtain ⟨saved, _, scrub⟩ := Submit.«protected» a tr
  have start : point t.toCore 0x11e450 t.reads t.ax 0 t.dx t.zf t.cf = t := by
    rw [← pc, ← cx]; rfl
  obtain ⟨v, path, addr, stack, zero, mem, reads, rx, sent, regs⟩ :=
    Mask.ret (st := st) (d := d) (c := t.toCore) (i := t.reads) (ax := t.ax)
      (dx := t.dx) (z := t.zf) (f := t.cf) text sp (saved.transport (fun _ _ _ => rfl))
  rw [start] at path
  refine ⟨v, path, ⟨addr, stack, zero, regs⟩, mem, reads, rx, sent, ServiceResidentBus.certify ?_⟩
  refine ⟨Scrub.ret_link (w := machine v) (clean := false) ?_ zero, ?_⟩
  · apply Scrub.Text.move scrub
    intro p _
    exact congrFun mem p
  · apply ready_frame (Controller.source_ready a.ready.ready.source)
    intro p off
    unfold Written Scanned at off
    change Prime.image v.base.m.mem p = Prime.image s.base.m.mem p
    unfold Prime.image
    rw [mem, tr.keep _ (by unfold Away; omega)]

#print axioms return_failed
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
