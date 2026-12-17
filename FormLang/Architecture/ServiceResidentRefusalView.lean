import FormLang.Architecture.ServiceResidentRefusalLive

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
/-- The two UART cursors are absolute. During cleanup the CPU is the
frozen RET input to the wipe; the actual modified bytes are determined
by the scrub state's store history, not by this CPU alone. -/
structure View where
  reads : Nat
  rx : Nat
  sent : List UInt8
  base : XSt

def view : State → Option View
  | .send r t => some ⟨t.reads,r,t.sent,Transmit.machine t⟩
  | .ack t => some ⟨t.reads,t.rx,t.sent,Echo.machine t⟩
  | .fault i r out s => some ⟨i,r,out,s.cpu⟩
  | .post (.active t) | .post (.scrub t _) => some ⟨t.reads,t.rx,t.sent,Enroll.machine t⟩
  | .post (.before _) => none

/-- The cut's remaining budget fixes the exact progress of the mapped wipe.
No scrub probes until all zero stores have been issued. -/
def Wiping (left : Nat) : State → Prop
  | .post (.scrub v w) => ∃ j, j + left = 20523 ∧
      Scrub.Prefix resident (bytes (Enroll.machine v)) j w ∧ (j < 20523 → w.out = none) ∧
      (j ≤ 10256 → w.probes = []) ∧ (10256 ≤ j → w.stores = (writes resident).reverse)
  | _ => True

def Exterior (v x : XSt) := ∀ p, ¬ Echo.Scratch p → x.m.mem p = v.m.mem p

/-- A prefix of the single instruction clock, including refused attempts.
Replaying the prefix needs agreement only on what has been read, not
on earlier traffic, later samples, or the interrupt supply. -/
structure Cut (origin v : XSt) (ie : Bool) (st d : Status) (i r : Nat) (out : List UInt8)
    (k left : Nat) (z : State) (y : View) : Prop where
  seen : view z = some y
  status : i ≤ y.reads ∧ y.reads ≤ i+52000000
  data : r ≤ y.rx ∧ y.rx ≤ r+17
  output : ∃ m, m ≤ 35 ∧ y.sent = out ++ (Answer.record v).take m
  memory : Exterior v y.base
  wipe : Wiping left z
  replay : ∀ (u w : Status) (g : Mask.Supply),
    (∀ q, i ≤ q → q < y.reads → u q = st q) → (∀ q, r ≤ q → q < y.rx → w q = d q) →
      run origin ie u w g k (start v i r out) = some z

variable {origin v ie st d i r out k left z y}

theorem Cut.run_at (p : Cut origin v ie st d i r out k left z y) (irq : Mask.Supply) :
    run origin ie st d irq k (start v i r out) = some z :=
  p.replay st d irq (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem send_view (r : Nat) (t : Transmit.S) (left : Nat) :
    view (send r t) = some ⟨t.reads,r,t.sent,Transmit.machine t⟩ ∧ Wiping left (send r t) := by
  unfold send
  split
  · exact ⟨rfl,trivial⟩
  split
  · simp only [view,Echo.initial_machine]; exact ⟨rfl,trivial⟩
  · exact ⟨rfl,trivial⟩

theorem ack_view (t : Echo.S) (left : Nat) :
    view (ack t) = some ⟨t.reads,t.rx,t.sent,Echo.machine t⟩ ∧ Wiping left (ack t) := by
  unfold ack
  split <;> exact ⟨rfl,trivial⟩

#print axioms Cut.run_at
#print axioms send_view
#print axioms ack_view

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
