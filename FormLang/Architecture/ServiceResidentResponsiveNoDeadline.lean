import FormLang.Architecture.ServiceResidentResponsiveStall

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe

/-- Qualitative responsiveness gives no uniform projected mask deadline. -/
theorem arbitrary_wait {x s} (a : Mask.Start x s) (d : Status) (k : Nat) :
    ∃ st irq t, ResponsiveInput st irq ∧ Mask.follow st d irq k s = some t ∧
      t.rx = s.rx ∧ ¬Mask.exit t.pc ∧ ∃ n v, k < n ∧ Mask.Clock st d irq s n v := by
  let stop := s.reads + (k+1)
  let st : Status := fun i => if i < stop then 0 else 1
  let irq : Mask.Supply := fun _ => some ⟨true, fun v => v == 32⟩
  have offer : ∀ i, Mask.Offered irq i := fun _ => ⟨_,rfl,rfl,rfl⟩
  have resp : ResponsiveInput st irq := by
    refine ⟨?_, fun i _ => offer i⟩
    intro i
    refine ⟨stop+1, fun h => ?_⟩
    have miss := (h stop (Nat.lt_succ_self _)).2
    rw [show st (i+stop) = 1 from ite_eq_right (by omega)] at miss
    contradiction
  have q : Traffic.Quiet st false s.reads (k+1) := by
    intro j hj
    rw [show st (s.reads+j) = 0 from ite_eq_left (Nat.add_lt_add_left hj _)]
    exact ⟨rfl,rfl⟩
  obtain ⟨_,p,w,_,_⟩ := a.wait q (f := irq) (fun _ _ => offer _) d
  have lt : k < Mask.lowCost (k+1) := by simp [Mask.lowCost]; omega
  obtain ⟨t,pre,post⟩ := p.cut k (Nat.le_of_lt lt)
  obtain ⟨n,v,c⟩ := finishes resp a d
  have longer : k < n := Nat.lt_of_lt_of_le lt ((c.cost _).mp (by rw [p.run]; exact nofun))
  refine ⟨st,irq,t,resp,pre.run, Nat.le_antisymm (Nat.le_trans post.effect.2.1
    (Nat.le_of_eq w.rx)) pre.effect.2.1, ?_, n,v,longer,c⟩
  exact fun done => Nat.ne_of_lt longer ((c.first k).mp ⟨t,pre.run,done⟩)

#print axioms arbitrary_wait

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
