import FormLang.Architecture.ServiceResidentRenewWipe
import FormLang.Architecture.ServiceResidentRenewExtend
import FormLang.Architecture.ServiceResidentRenewLift
import FormLang.Architecture.ServiceResidentRenewBefore
import FormLang.Architecture.ServiceResidentRenewObserved

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
variable {origin : XSt} {count n i : Nat} {u w : Status} {irq : Mask.Supply} {s t q : S}

/-- At the RET boundary use the mapped zero-length scrub prefix, not the
last active state. For the search boundary there is no scrub. -/
theorem Decision.slice (p : Decision origin count u w irq s n t) (ie : Bool)
    (le : i ≤ n + Done.extra t) :
    ∃ ph q, Slice origin count ie u w irq s i (n+Done.extra t-i) ph q := by
  by_cases ret : t.pc = 0x1003da
  · by_cases early : i < n
    · exact p.live_at ie (Nat.le_of_lt early) (fun eq => (Nat.ne_of_lt early eq).elim) _
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
      obtain ⟨ph,path⟩ := p.wipe_at ie ret j (Nat.le_of_add_le_add_left le)
      rw [Nat.add_sub_add_left]
      exact ⟨ph,t,path⟩
  · rw [Done.extra,ite_eq_right ret,Nat.add_zero] at le
    exact p.live_at ie le (fun _ => ret) _

open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs tx ticks z}
variable {c : Call} {gs : List Entry} {y : XSt}
variable {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs tx ticks z}
variable {b : Notify.Phase}


theorem early {m} (old : Notify.Cycle r u w m (.send s)) (ie : Bool) (le : i ≤ m)
    (left : Nat) : ∃ ph view, Cut r ie u w irq i left ph view := by
  obtain ⟨_,_,p⟩ := old.reached ie le
  have rest := (old.cut (p.reached irq)).2.2.2
  exact ⟨_,_,lifted (before p rest)⟩

theorem Cycle.reached (p : Cycle r u w irq k b) (ie : Bool) (le : i ≤ k) :
    ∃ ph view, Cut r ie u w irq i (k-i) ph view := by
  cases p with
  | wire old =>
    obtain ⟨_,_,cut⟩ := old.reached ie le
    exact ⟨_,_,lifted cut⟩
  | @later m s h q old a0 decision =>
    by_cases pre : i ≤ m
    · exact early old ie pre _
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge pre)
      obtain ⟨_,_,next⟩ := decision.slice ie (Nat.le_of_add_le_add_left le)
      rw [Nat.add_sub_add_left]
      exact ⟨_,_,extend old a0 next⟩

theorem Cycle.cut (p : Cycle r u w irq k b) {ie ph}
    (run : drive origin ie u w irq i (Notify.beginAt v a.first (Echo.cursor a) a.out) = some ph) :
    i ≤ k ∧ (Notify.Final ph ↔ i = k) ∧ (∃ view, Cut r ie u w irq i (k-i) ph view) ∧
      drive origin ie u w irq (k-i) ph = some b := by
  obtain ⟨all,term⟩ := p.execute ie
  obtain ⟨bound,stop,rest⟩ := exact_time all term i
  have hi := bound.mp (by rw [run]; exact nofun)
  obtain ⟨_,view,cut⟩ := p.reached ie hi
  cases Option.some.inj (run.symm.trans cut.reached)
  refine ⟨hi,⟨fun atEnd => stop.mp ⟨_,run,atEnd⟩,?_⟩,⟨view,cut⟩,rest _ run⟩
  rintro rfl
  cases Option.some.inj (run.symm.trans all)
  exact term

#print axioms Decision.slice
#print axioms early
#print axioms Cycle.reached
#print axioms Cycle.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
