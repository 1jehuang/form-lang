import FormLang.Architecture.ServiceResidentNotifyLift
import FormLang.Architecture.ServiceResidentNotifyEarly
import FormLang.Architecture.ServiceResidentNotifySuffix
import FormLang.Architecture.ServiceResidentNotifySuffixCut
import FormLang.Architecture.ServiceResidentNotifyRecord
import FormLang.Architecture.ServiceResidentNotifyExecute

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z}

/-- Every prefix of one cycle, including the tick where the drained
selector enters NEXT and the tick where a refusal enters cleanup. -/
theorem Cycle.reached (h : Cycle r u w k b) (ie : Bool) {i} (le : i ≤ k) :
    ∃ ph s, Cut r ie u w i (k-i) ph s := by
  cases h with
  | wire old | hit _ old =>
    obtain ⟨_,_,p⟩ := old.reached ie le
    exact ⟨_,_,lifted r p⟩
  | @drain m ack y n last empty old nxt =>
    subst gs
    by_cases early : i ≤ m
    · obtain ⟨_,_,p⟩ := old.reached ie early
      have rest := (old.cut (p.reached (fun _ => none))).2.2.2
      rw [show m+n-i = (m-i)+n by omega]
      exact ⟨_,_,(lifted r p).before rest _⟩
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
      obtain ⟨_,_,slice⟩ := nxt.reached ie (Nat.le_of_add_le_add_left le)
      obtain ⟨view,cut⟩ := (old.cut (old.execute ie (fun _ => none)).1).2.2.1
      have eq : (⟨ack.reads,ack.rx,ack.sent,y⟩ : Refusal.View) = view :=
        Option.some.inj cut.seen
      subst view
      rw [Nat.sub_self] at cut
      rw [Nat.add_sub_add_left]
      exact ⟨_,_,extend r cut (acknowledged r old).1 slice⟩

/-- A successful call to the evaluator is precisely a prefix of this
cycle, with its unique final time and the full remaining run. -/
theorem Cycle.cut (h : Cycle r u w k b) {ie irq i ph}
    (path : drive origin ie u w irq i (beginAt v a.first (Echo.cursor a) a.out) = some ph) :
    i ≤ k ∧ (Final ph ↔ i = k) ∧ (∃ s, Cut r ie u w i (k-i) ph s) ∧
      drive origin ie u w irq (k-i) ph = some b := by
  obtain ⟨endAt,final⟩ := h.execute ie irq
  obtain ⟨bound,stop,rest⟩ := exact_time endAt final i
  have hi := bound.mp (by rw [path]; exact nofun)
  obtain ⟨_,s,p⟩ := h.reached ie hi
  cases Option.some.inj (path.symm.trans (p.reached irq))
  refine ⟨hi,⟨fun f => stop.mp ⟨_,path,f⟩,?_⟩,⟨_,p⟩,rest _ path⟩
  rintro rfl
  cases Option.some.inj (path.symm.trans endAt)
  exact final

#print axioms Cycle.reached
#print axioms Cycle.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
