import FormLang.Architecture.ServiceResidentRefillWindow
import FormLang.Architecture.ServiceResidentRefillTail
import FormLang.Architecture.ServiceResidentRefillBefore
import FormLang.Architecture.ServiceResidentRefillExtend

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {ph : Phase} {ie : Bool}
variable {left : Nat} {view : Refusal.View} {q : S} {p : Notify.Phase} {res : Done.State}

theorem Outcome.cut (o : Outcome ram origin h i count bank s u w m res) (ie : Bool) (le : j ≤ m) :
    ∃ t q, Slice origin ie u w s j (m-j) t q := by
  cases o with
  | probe read => exact read.window ie le
  | @abort k y v p bad =>
    by_cases early : j ≤ k
    · obtain ⟨_,_,rd,_,rx⟩ := recovery p bad
      obtain ⟨q,cut⟩ := window bad.path rd (Nat.le_of_lt rx) origin ie (k+20532-j) early
      exact ⟨_,_,cut⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
    rw [Nat.add_sub_add_left]
    exact tail p bad ie (Nat.le_of_add_le_add_left le)

/-- A cut at the exact handoff is represented once, with no extra tick.
Earlier cuts cannot contain scrub stores if the later read was reached. -/
theorem Cycle.reached (p : Cycle (h := h) r u w irq m ph) (ie : Bool) (le : i ≤ m) :
    ∃ next view, Cut (h := h) r ie u w irq i (m-i) next view := by
  cases p with
  | prior ready =>
    obtain ⟨_,_,cut⟩ := ready.reached ie le
    exact ⟨_,_,lifted cut⟩
  | @refill k n s t admit o =>
    by_cases early : i < k
    · obtain ⟨_,_,cut⟩ := admit.cycle.reached ie (Nat.le_of_lt early)
      have next := (admit.cycle.cut cut.reached).2.2.2
      exact ⟨_,_,lifted (before cut next)⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    obtain ⟨_,_,cut⟩ := o.cut ie (Nat.le_of_add_le_add_left le)
    rw [Nat.add_sub_add_left]
    exact ⟨_,_,extend admit cut⟩

theorem Cycle.cut {last : Phase} (p : Cycle (h := h) r u w irq j last)
    (run : drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some ph) :
    m ≤ j ∧ (Final ph ↔ m = j) ∧
    (∃ view, Cut (h := h) r ie u w irq m (j-m) ph view) ∧
    drive origin ie u w irq (j-m) ph = some last := by
  obtain ⟨ran,term⟩ := p.execute ie
  obtain ⟨bound,stop,rest⟩ := exact_time ran term m
  have le := bound.mp (by rw [run]; exact nofun)
  obtain ⟨_,view,cut⟩ := p.reached ie le
  cases Option.some.inj (run.symm.trans cut.reached)
  refine ⟨le,⟨fun fin => stop.mp ⟨_,run,fin⟩,?_⟩,⟨view,cut⟩,rest _ run⟩
  rintro rfl
  cases Option.some.inj (run.symm.trans ran)
  exact term

#print axioms Outcome.cut
#print axioms Cycle.reached
#print axioms Cycle.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
