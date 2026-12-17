import FormLang.Architecture.ServiceResidentRepeatView
import FormLang.Architecture.ServiceResidentRepeatSplit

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

private theorem total_clock {m j p q p' origin ie u w irq}
    (left : Refill.drive origin ie u w irq m p = some p') (done : Refill.Final p')
    (right : Refill.drive origin ie u w irq j p = some q) (stop : Refill.Final q) :
    m = j ∧ p' = q := by
  have eq := (Refill.exact_time right stop m).2.1.mp ⟨_,left,done⟩
  subst m
  exact ⟨rfl, Option.some.inj (left.symm.trans right)⟩

theorem Handoff.first (p : Handoff (h := h) r u w irq m v o) {q : S}
    (run : Refill.drive origin ie u w irq j (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some (.read (.active q)))
    (pc : q.pc = 0x11ec40) : m = j ∧ v = q := by
  obtain ⟨left,stop⟩ := p.call.execute ie
  obtain ⟨eq,same⟩ := total_clock left stop run pc
  cases same
  exact ⟨eq,rfl⟩

theorem Handoff.boundary (p : Handoff (h := h) r u w irq m v o) (ie : Bool) :
    Refill.Cut (h := h) r ie u w irq m (m-m) (.read (.active v)) ⟨v.reads,v.rx,v.sent,machine v⟩ := by
  obtain ⟨q,cut⟩ := (p.call.cut (p.call.execute ie).1).2.2.1
  have eq : some (Refusal.View.mk v.reads v.rx v.sent (machine v)) = some q := cut.seen
  rw [Option.some.inj eq]
  exact cut

/-- If the earlier projection really stopped, the extended drive did not
silently take a scheduler step under a reused sequence number. -/
theorem earlier {q : Refill.Phase} (p : Refill.Cycle (h := h) r u w irq j q)
    (same : latch q = .prior q)
    (run : drive origin ie u w irq m (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph) :
    ∃ t, ph = .prior t ∧ latch t = .prior t ∧
      Refill.drive origin ie u w irq m (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some t := by
  rcases Repeat.split run with old | ⟨_,_,_,_,prior,pc,_⟩
  · exact old
  · obtain ⟨left,stop⟩ := p.execute ie
    obtain ⟨_,rfl⟩ := total_clock left stop prior pc
    rw [latch,ite_eq_left pc] at same
    contradiction

#print axioms Handoff.first
#print axioms Handoff.boundary
#print axioms earlier

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
