import FormLang.Architecture.ServiceResidentRenewAll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {ie : Bool} {i left : Nat} {ph : Notify.Phase} {view : Refusal.View} {q : S}

private theorem blocked {m} (old : Notify.Cycle r u w m (.send s)) (a0 : Reader ram origin nonce e a bank s)
    (h : Mask.Forever u w irq s ∨ ∃ n q, Mask.Stuck u w irq s n q)
    (path : drive origin ie u w irq i (Notify.beginAt v a.first (Echo.cursor a) a.out) = some ph) (left : Nat) :
    ∃ view, Cut r ie u w irq i left ph view := by
  by_cases pre : i ≤ m
  · obtain ⟨_,view,p⟩ := early (irq := irq) old ie pre left
    cases Option.some.inj (path.symm.trans p.reached)
    exact ⟨view,p⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge pre)
  have quiet : ∃ q, Mask.Path u w irq j s q ∧ q.rx = s.rx ∧ ¬ Mask.exit q.pc := by
    rcases h with all | ⟨n,q,park⟩
    · exact all.every j
    · apply park.cuts
      apply Nat.le_of_not_gt
      intro gt
      have past := (halted old a0 park ie).2.1 (m+j) (by omega)
      rw [path] at past
      contradiction
  obtain ⟨q,hq,rx,live⟩ := quiet
  have cut := extend old a0 (idle hq rx live ie left)
  cases Option.some.inj (path.symm.trans cut.reached)
  exact ⟨_,cut⟩

/-- No terminal or eventual-success hypothesis. Every defined prefix has
a replayable, sanitized view. Either the entire exact suffix is available
or no terminal cut exists and the processor never enters a wipe. -/
theorem prefix_run (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) (m : Literal x.m.mem)
    (path : drive origin ie u w irq i (Notify.beginAt v a.first (Echo.cursor a) a.out) = some ph) :
    (∃ k b, Cycle r u w irq k b ∧ i ≤ k ∧ (Notify.Final ph ↔ i = k) ∧
      (∃ view, Cut r ie u w irq i (k-i) ph view) ∧ drive origin ie u w irq (k-i) ph = some b) ∨
    ((∀ k b, drive origin ie u w irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some b → ¬ Notify.Final b) ∧
      ∀ left, ∃ view, Cut r ie u w irq i left ph view) := by
  rcases total r m u w irq with ⟨k,b,p⟩ | ⟨_,_,old,a0,h⟩
  · exact .inl ⟨k,b,p,p.cut path⟩
  · exact .inr ⟨fun _ _ run => no_exit old a0 h ie run,blocked old a0 h path⟩

#print axioms prefix_run

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
