import FormLang.Architecture.ServiceResidentRepeatHandoff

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
/-- Before a wipe this is the live word machine. While wiping, 'base'
is the frozen input; the actual store history is given by 'cleanup'. -/
def view : Phase → Option Refusal.View
  | .prior p => Notify.snapshot (Refill.phase p)
  | .scan io q => some ⟨io.reads,io.rx,io.sent,q.cpu⟩
  | .issue io q => some ⟨io.reads,io.rx,io.sent,q.cpu⟩
  | .failed p => Refusal.view p

def cleanup (left : Nat) : Phase → Prop
  | .prior p => Renew.cleanup left (Refill.phase p)
  | .failed p => Refusal.Wiping left p
  | _ => True

/-- The next scheduler uses private stack and ready memory. Admission may
additionally touch exactly its spill cells and the selected account. -/
def Protected (owner : Nat) (x y : XSt) : Prop :=
  ∀ p, ¬ Scheduler.Private p → ¬ Scheduler.GP p → Issue.Away owner p → y.m.mem p = x.m.mem p

structure Slice (v : S) (owner left : Nat) (p : Phase) (y : XSt) : Prop where
  seen : view p = some ⟨v.reads,v.rx,v.sent,y⟩
  memory : Protected owner (machine v) y
  wipe : cleanup left p

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Visit} {ph : Phase} {ie : Bool}

/-- A common interface on *both* sides of the CALL. Before the selector
starts, no account exceptions are permitted. Subsequently 'selected' names
the single owner actually chosen in this new batch. -/
structure Cut (_r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (ie : Bool)
    (u w : Status) (irq : Mask.Supply) (i left : Nat) (ph : Phase)
    (q : Refusal.View) (selected : Option Nat) : Prop where
  seen : view ph = some q
  status : a.first ≤ q.reads
  rx : Echo.cursor a ≤ q.rx ∧ q.rx ≤ Echo.cursor a+4339
  sent : ∃ m, m ≤ 59 ∧ q.sent = a.out ++
    (e.bytes h.nonce ++ Notify.payload e.number ++ Sys.KResident.done e.number).take m
  clean : Controller.CleanStage q.base
  held : ∀ p, p < 16 → selected ≠ some p → Admission.account Admission.bankLayout q.base p = bank p
  exterior : ∀ p, Submit.Away p → ¬ Echo.Scratch p → ¬ Scheduler.Private p → ¬ Scheduler.GP p →
    (∀ j, selected = some j → Issue.Away j p) → q.base.m.mem p = pub.m.mem p
  wipe : cleanup left ph
  replay : ∀ (u' w' : Status) (g : Mask.Supply),
    (∀ p, a.first ≤ p → p < q.reads → u' p = u p) →
    (∀ p, Echo.cursor a ≤ p → p < q.rx → w' p = w p) →
    (∀ p, a.first+63 ≤ p → p < q.reads → g p = irq p) →
    drive origin ie u' w' g i (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph

#print axioms view
#print axioms cleanup
#print axioms Protected

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
