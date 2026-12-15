import FormLang.Architecture.ServiceResidentTraffic

/-!
# Fixed-wire resident UART access minimum

Competitors need not follow the resident schedule, even across directions.
Assume a complete finite log, one data access per successful byte, no DMA or
bypass, and no initial readiness credit. Each ready LSR read is credited to
**one** direction (even when both bits are set), for at most one transfer.
This is a polling discipline, not a claim about what a UART enforces.
Only data and LSR accesses are priced, not cycles, other operations, or
algorithms and protocols free to change the two byte streams.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Traffic
open Sys.KResident

namespace Port

inductive Event where
  | hit (tx : Bool)
  | miss
  | move (op : Op)
  | unusedData
  | other

abbrev Trace := List Event

def moved : Trace → List Op
  | [] => []
  | .move op :: t => op :: moved t
  | _ :: t => moved t

def data : Trace → Nat
  | [] => 0
  | .move _ :: t | .unusedData :: t => data t + 1
  | _ :: t => data t

def lsr : Trace → Nat
  | [] => 0
  | .hit _ :: t | .miss :: t => lsr t + 1
  | _ :: t => lsr t

/-- Outstanding observations, newest first. A transfer may select any
matching observation but removes that occurrence. Unused credits are OK. -/
inductive Fresh : List Bool → Trace → Prop where
  | done {c} : Fresh c []
  | hit {c d t} : Fresh (d :: c) t → Fresh c (.hit d :: t)
  | move {a b : List Bool} {op : Op} {t} : Fresh (a ++ b) t →
      Fresh (a ++ op.transmit :: b) (.move op :: t)
  | miss {c t} : Fresh c t → Fresh c (.miss :: t)
  | unused {c t} : Fresh c t → Fresh c (.unusedData :: t)
  | other {c t} : Fresh c t → Fresh c (.other :: t)

structure Competes (input output : Bytes) (t : Trace) : Prop where
  rx : stream false (moved t) = input
  tx : stream true (moved t) = output
  fresh : Fresh [] t

theorem Fresh.bound {c t} (ok : Fresh c t) :
    (moved t).length ≤ data t ∧ (moved t).length ≤ lsr t + c.length := by
  induction ok <;> simp [moved, data, lsr] at * <;> omega

theorem Competes.bound {input output t} (ok : Competes input output t) :
    input.length + output.length ≤ data t ∧ input.length + output.length ≤ lsr t := by
  have size := length (moved t)
  rw [ok.rx, ok.tx] at size
  simpa only [size, List.length_nil, Nat.add_zero] using ok.fresh.bound

/-- The event projection of the constant-ready walk. -/
def projection : List Op → Trace
  | [] => []
  | op :: ops => .hit op.transmit :: .move op :: projection ops

theorem project (ops : List Op) : Fresh [] (projection ops) ∧
    moved (projection ops) = ops ∧ data (projection ops) = ops.length ∧
    lsr (projection ops) = ops.length := by
  induction ops with
  | nil => exact ⟨.done,rfl,rfl,rfl⟩
  | cons op ops ih =>
    refine ⟨.hit (.move (a := []) (b := []) ih.1), ?_⟩
    simp [projection, moved, data, lsr, ih.2.1, ih.2.2.1, ih.2.2.2]

/-- Every projected pair really corresponds to a single successful poll,
including the idle case. The status index advances by exactly one. -/
theorem project_step (i : Nat) (op : Op) (ops : List Op) :
    projection (op :: ops) = .hit op.transmit :: .move op :: projection ops ∧
    Poll (fun _ => 0x21) i op (i+1) true := by
  refine ⟨rfl, ready (n := 0) (fun _ lt => by omega) ?_ (fun _ => by decide)⟩
  simp only [Ready]; cases op.transmit <;> decide

end Port

open Port

theorem port_minimum {input output h rs es u} (run : Session input output h rs es u) :
    Invoice input output h rs es u ∧
    (∀ t, Competes input output t → input.length + output.length ≤ data t ∧
      input.length + output.length ≤ lsr t ∧
      2 * (44 + 16*h.accounts.length + (rs.map batchCost).sum) ≤ data t + lsr t) ∧
    Walk (fun _ => 0x21) 0 (schedule h rs) (input.length + output.length) true
      (moved (projection (schedule h rs))) ∧
    Competes input output (projection (schedule h rs)) ∧
    data (projection (schedule h rs)) = input.length + output.length ∧
    lsr (projection (schedule h rs)) = input.length + output.length := by
  have bill := session_exact run
  have order := ordered run
  obtain ⟨fresh, moves, reads, polls⟩ := Port.project (schedule h rs)
  refine ⟨bill, ?_, by rw [moves]; exact immediate run, ⟨?_,?_,fresh⟩, reads.trans order.data, polls.trans order.data⟩
  · intro t ok
    obtain ⟨d,p⟩ := ok.bound
    exact ⟨d,p,by rw [← bill.both]; omega⟩
  · rw [moves, order.rx]
  · rw [moves, order.tx]

namespace Port

/-- A relaxed machine retaining ready observations across transfers. -/
def Reusable (c : List Bool) : Trace → Prop
  | [] => True
  | .hit d :: t => Reusable (d :: c) t
  | .move op :: t => op.transmit ∈ c ∧ Reusable c t
  | _ :: t => Reusable c t

private theorem replay (ops : List Op) :
    Reusable [true,false] (ops.map Event.move) ∧ moved (ops.map Event.move) = ops ∧
    data (ops.map Event.move) = ops.length ∧ lsr (ops.map Event.move) = 0 := by
  induction ops with
  | nil => exact ⟨trivial,rfl,rfl,rfl⟩
  | cons op ops ih =>
    have mem : op.transmit ∈ [true,false] := by cases op.transmit <;> simp
    simp only [List.map_cons, Reusable, moved, data, lsr, List.length_cons]
    exact ⟨⟨mem,ih.1⟩, congrArg (op :: ·) ih.2.1, congrArg Nat.succ ih.2.2.1, ih.2.2.2⟩

/-- Even the same global byte order no longer forces the poll minimum. -/
theorem reuse_counterexample {input output h rs es u} (run : Session input output h rs es u) :
    ∃ t, Reusable [] t ∧ moved t = schedule h rs ∧ stream false (moved t) = input ∧
      stream true (moved t) = output ∧ data t = input.length + output.length ∧
      lsr t = 2 ∧ lsr t < input.length + output.length := by
  have ord := ordered run
  obtain ⟨ok,m,d,p⟩ := replay (schedule h rs)
  refine ⟨.hit false :: .hit true :: (schedule h rs).map Event.move, ok, m,
    (congrArg (stream false) m).trans ord.rx, (congrArg (stream true) m).trans ord.tx,
    d.trans ord.data, ?_, ?_⟩
  · simp [lsr,p]
  · simp only [lsr,p]; have := (session_exact run).both; omega

end Port

#print axioms port_minimum
#print axioms Port.project_step
#print axioms Port.reuse_counterexample

end FormLang.Architecture.ServiceResidentWitnessElf.Traffic
