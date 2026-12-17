import FormLang.Architecture.ServiceResidentRepeatAfter
import FormLang.Architecture.ServiceResidentRepeatObserved

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Visit} {ph : Phase} {ie : Bool}

/-- The exception for the selected account, if any, is justified by an
actual next CALL and decision on the same input stream. -/
def Tracked (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (ie : Bool)
    (u w : Status) (irq : Mask.Supply) (m left : Nat) (ph : Phase) :=
  (∃ q, Cut (h := h) r ie u w irq m left ph q none) ∨
  ∃ k v o j q, Handoff (h := h) r u w irq k v o ∧ m = k+j ∧ j ≤ o.span ∧ left = o.span-j ∧
    Cut (h := h) r ie u w irq m left ph q (some o.entry.frame.owner) ∧
    ∀ (st d : Status) (g : Mask.Supply), drive origin ie st d g left ph = some o.finish

private theorem track {last} (p : Cycle (h := h) r u w irq j last)
    (run : drive origin ie u w irq m (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph) : Tracked (h := h) r ie u w irq m (j-m) ph := by
  cases p with
  | previous ending same =>
    obtain ⟨q,rfl,same',path⟩ := earlier ending same run
    obtain ⟨_,cut⟩ := (ending.cut path).2.2.1
    exact .inl ⟨_,previous cut same'⟩
  | @next n v o ho =>
    rcases Repeat.split run with ⟨t,rfl,same,path⟩ | ⟨k,q,l,rfl,path,pc,post⟩
    · obtain ⟨_,_,⟨_,cut⟩,rest⟩ := ho.call.cut path
      exact .inl ⟨_,previous (before cut rest) same⟩
    · obtain ⟨rfl,rfl⟩ := ho.first path pc
      obtain ⟨q,cut⟩ := ho.after post
      rw [Nat.add_sub_add_left]
      refine .inr ⟨_,_,_,_,q,ho,rfl,?_,rfl,cut,?_⟩
      · obtain ⟨_,_,_,_,_,_,_,a⟩ := ho
        obtain ⟨ran,stop⟩ := a.execute ie u w irq
        exact (exact_time ran stop l).1.mp (by rw [post]; exact nofun)
      · obtain ⟨_,_,_,_,_,_,_,a⟩ := ho
        exact fun st d g => (a.stable ie irq post st d g).2

theorem Cycle.cut {last} (p : Cycle (h := h) r u w irq j last)
    (run : drive origin ie u w irq m (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph) :
    m ≤ j ∧ (Final ph ↔ m = j) ∧ Tracked (h := h) r ie u w irq m (j-m) ph ∧
    drive origin ie u w irq (j-m) ph = some last := by
  obtain ⟨ran,out⟩ := p.execute ie
  obtain ⟨size,term,resume⟩ := exact_time ran out m
  exact ⟨size.mp (by rw [run]; exact nofun),
    ⟨fun h => term.mp ⟨_,run,h⟩, fun h => by
      obtain ⟨q,same,stop⟩ := term.mpr h
      rw [Option.some.inj (run.symm.trans same)]
      exact stop⟩,track p run,resume _ run⟩

/-- Every defined prefix has a frame and consumable-window replay proof.
No elapsed-time promise is made at the idle low-mask wait. -/
theorem prefix_run (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Within x e)
    (run : drive origin ie u w irq m (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph) :
    (∃ j last, Cycle (h := h) r u w irq j last ∧ m ≤ j ∧ (Final ph ↔ m = j) ∧
      Tracked (h := h) r ie u w irq m (j-m) ph ∧ drive origin ie u w irq (j-m) ph = some last) ∨
    ((∀ j last, drive origin ie u w irq j (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some last → ¬ Final last) ∧
      ∀ left, ∃ q, Cut (h := h) r ie u w irq m left ph q none) := by
  rcases total r lit permit small u w irq with ⟨_,_,p⟩ | ⟨_,_,old,ready,idle⟩
  · exact .inl ⟨_,_,p,p.cut run⟩
  · exact .inr ⟨fun _ _ path => (waiting lit permit old ready idle path 0).1,
      fun left => (waiting lit permit old ready idle run left).2⟩

#print axioms Tracked
#print axioms Cycle.cut
#print axioms prefix_run

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
