import FormLang.Architecture.ServiceResidentNotifyView
import FormLang.Architecture.ServiceResidentNotifyEpilogue
import FormLang.Architecture.ServiceResidentNotifyWipe

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
/-- All post-failure cuts. At tick nine the CPU becomes the frozen input
of the scrub. Both I/O cursors and the emitted prefix are unchanged. -/
theorem Recovery.cut {origin st d t v} (a : Recovery origin st d t v)
    (ie : Bool) {k : Nat} (le : k ≤ 20532) :
    ∃ ph s, snapshot ph = some s ∧ s.reads = t.reads ∧ s.rx = t.rx ∧ s.sent = t.sent ∧
      s.base.m.mem = t.base.m.mem ∧ Notify.cleanup (20532-k) ph ∧
      ∀ (u w : Status) (irq : Mask.Supply),
        drive origin ie u w irq k (target ie t) = some ph := by
  by_cases early : k < 9
  · obtain ⟨b,_,rest,i,r,out,mem,replay⟩ := a.return_at ie k (by omega)
    rw [show 9-k = (8-k)+1 by omega] at rest
    have low := rest.1.lo
    have off : b.pc ≠ 0x1003da := by omega
    simp only [Done.hand,ite_eq_right off] at replay
    exact ⟨post (.active b),⟨b.reads,b.rx,b.sent,machine b⟩,rfl,i,r,out,mem,trivial,replay⟩
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
    obtain ⟨w,p,o,probes,stores,replay⟩ := a.wipe_at ie l (by omega)
    exact ⟨post (.scrub v w),⟨v.reads,v.rx,v.sent,machine v⟩,rfl,a.reads,a.rx,a.sent,
      a.mem,⟨l,by omega,p,o,probes,stores⟩,replay⟩

#print axioms Recovery.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
