import FormLang.Architecture.ServiceResidentNotifyFinish
import FormLang.Architecture.ServiceResidentNotifyAgain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

theorem Recovery.return_at {origin st d s v} (a : Recovery origin st d s v)
    (ie : Bool) (k : Nat) (le : k ≤ 9) :
    ∃ t, Mask.Trail st d k s t ∧ Mask.Trail st d (9-k) t v ∧
      t.reads = s.reads ∧ t.rx = s.rx ∧ t.sent = s.sent ∧ t.base.m.mem = s.base.m.mem ∧
      ∀ (u data : Status) (irq : Mask.Supply), drive origin ie u data irq k (target ie s) =
        some (post (Done.hand ie t)) := by
  obtain ⟨t,p,q⟩ := a.body.cut k le
  obtain ⟨lo,rx,sent,replay⟩ := Mask.run_effect p.run
  obtain ⟨hi,top,_⟩ := Mask.run_effect q.run
  rw [a.reads] at hi
  rw [a.rx] at top
  have reads : t.reads = s.reads := Nat.le_antisymm hi lo
  have recv : t.rx = s.rx := Nat.le_antisymm top rx
  refine ⟨t,p,q,reads,recv,sent,a.return_mem le p.run,?_⟩
  intro u w g
  obtain ⟨y,path,_⟩ := (a.again u w).body.cut k le
  have same := replay u w (by rw [reads]; exact fun _ h l => (Nat.not_lt_of_ge h l).elim)
    (by rw [recv]; exact fun _ h l => (Nat.not_lt_of_ge h l).elim)
  have eq : y = t := Option.some.inj (path.run.symm.trans same)
  subst y
  rw [target, ite_eq_left a.pc]
  exact drive_post (Done.active_run (Done.Flow.cpu (.cpu path)).run)

#print axioms Recovery.return_at

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
