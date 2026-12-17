import FormLang.Architecture.ServiceResidentRefill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open Sys.KService (Bank)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}

private theorem paid_limit {x y : XSt} {e : Entry} {k : Nat}
    (paid : Controller.Measured x [e] y k) (small : counter x < e.number) :
    counter y ≤ e.number := by
  rw [paid.count]
  exact Nat.le_trans (Nat.add_le_add_left (List.length_filterMap_le _ [e]) _) small

private theorem transfer {v x : XSt} {n} (mem : v.m.mem = x.m.mem)
    (b : counter (Scheduler.advance x) ≤ n) : counter v ≤ n := by
  rw [(Scheduler.advance_frame x).count] at b
  unfold counter at b ⊢
  rwa [mem]

private theorem published {ram f nonce x e v bank fs} (src : Transmit.Source ram f nonce x e v bank fs)
    (small : counter x < e.number) : counter v ≤ e.number := by
  obtain ⟨n,_,_,_,_,b,_,_,paid,_,_,_,pub,_⟩ := src.path
  obtain ⟨_,_,delivery⟩ := paid.projected
  have le : counter x ≤ n := Nat.le_of_lt_succ (delivery.number ▸ small : counter x < n + 1)
  exact transfer pub.memory (paid_limit (paid.measure le) small)

/-- The wire, scheduler miss and mask reader preserve the charged timer. -/
theorem meter (p : Permit.Accepted r h.enabled u w irq k s) (small : counter x < e.number) :
    counter (machine s) ≤ e.number := by
  obtain ⟨_,_,⟨view,old⟩,_⟩ := p.cycle.cut (p.cycle.execute false).1
  have eq : ⟨s.reads,s.rx,s.sent,machine s⟩ = view := Option.some.inj old.seen
  subst view
  have same : counter (machine s) = counter pub :=
    old.exterior 0x117018 (by unfold Echo.Scratch; omega)
      (by unfold Scheduler.Private; omega) (by unfold Scheduler.GP; omega)
  exact Nat.le_trans (Nat.le_of_eq same) (published r.visit.receipt.sent.origin small)

#print axioms meter
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
