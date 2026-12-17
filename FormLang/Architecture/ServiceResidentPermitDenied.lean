import FormLang.Architecture.ServiceResidentPermitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

variable {origin : XSt} {u w : Status} {irq : Mask.Supply} {s : S} {enabled lo hi : Nat}

/-- Denial takes 17 steps after both bytes, versus eight for acceptance. -/
theorem Sample.deny {i : Nat} (p : Sample u w irq s lo hi) (rd : Renew.Ready origin i s)
    (same : s.r15 = enabled) (bad : Mask.pair w s &&& enabled ≠ Mask.pair w s) :
    ∃ q, Renew.Decision origin i u w irq s (Mask.acceptedCost (lo-s.reads) (hi-lo)+9) q ∧
      q.pc = 0x1003da ∧ q.ax = 0 ∧ q.reads = hi ∧ q.rx = s.rx+2 ∧ q.sent = s.sent := by
  rw [← same] at bad
  obtain ⟨pos,gt,_,v,path,h,reads⟩ := rd.start.both p.low p.interrupts p.high
  obtain ⟨q,z,e,num,rx⟩ := h.denied (st := u) (f := irq) bad
  have eq := num.trans reads
  have run : Mask.Path u w irq (Mask.acceptedCost (lo-s.reads) (hi-lo)+9) s q := by
    have joined := path.join z
    unfold Mask.acceptedCost
    exact (by omega : Mask.lowCost (lo-s.reads-1)+14+(Mask.pollCost (hi-lo)+8)+17 =
      Mask.lowCost (lo-s.reads-1)+6+8+Mask.pollCost (hi-lo)+8+8+9) ▸ joined
  refine ⟨q,?_,e.pc,e.zero,eq,rx,run.effect.2.2.1⟩
  refine .refused ⟨.denied p.low (eq.symm ▸ p.high) bad rx,run.clock e.done⟩ ?_
    (rd.close (.cpu run) e.pc e.zero e.regs)
  unfold Mask.acceptedCost Mask.lowCost Mask.pollCost
  split <;> split <;> omega

#print axioms Sample.deny
end FormLang.Architecture.ServiceResidentWitnessElf.Permit
