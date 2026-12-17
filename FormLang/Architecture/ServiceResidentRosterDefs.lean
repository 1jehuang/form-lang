import FormLang.Architecture.ServiceResidentRestartWire

/-! Audit one shared private transcript for all principals. The assignment
is supplied at boot, in enabled slot order. It is *not* derived from the
book: even honest principals may have identical checkpoints. This checker
assumes authentic assignments and a serialized starting directory; it
does not provide either, or make submitted records durable. -/
namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

abbrev Directory := Nat → Option Snapshot

structure Boot where
  seats : List (Nat × Nat) -- (guest slot, principal)
  header : Bytes
  initial : Bytes
  turns : List Exchange

def Boot.visit (b : Boot) (i : Nat) : Visit := ⟨i, b.header, b.initial, b.turns⟩

/-- Decode the private capture once. The parser's slot parameter only
labels a projection; no particular slot is required to be enabled. -/
def read? (seats : List (Nat × Nat)) (count : Nat) (wire : Bytes) : Option Boot := do
  let v ← visit? 0 count wire
  return ⟨seats, v.header, v.initial, v.turns⟩

def Boot.index (b : Boot) (p : Nat) := (b.seats.map Prod.swap).lookup p

def backed (a : Directory) (m : Book) (s : Nat × Nat) : Bool :=
  match a s.2, m.lookup s.1 with
  | some x, some y => same y x
  | _, _ => false

def Boot.update (b : Boot) (a : Directory) (n : Book) : Directory := fun p =>
  match b.index p with
  | some i => n.lookup i
  | none => a p

/-- Fail the entire boot on a repeated principal, missing or extra slot,
unknown account, checkpoint mismatch or failed approval. In particular
we never update a subset just because only some replies were observed. -/
def Boot.apply? (b : Boot) (a : Directory) : Option Directory := do
  let (h, m) ← start? b.header b.initial
  if b.seats.map Prod.fst = Sys.KResident.owners h.enabled ∧ (b.seats.map Prod.snd).Nodup ∧
      b.seats.all (backed a m) = true then
    let (_, n) ← check h h.start m b.turns
    return b.update a n
  else none

inductive Event where
  | boot (b : Boot)
  | gap (p : Nat) (g : Lost)

def step (a : Directory) : Event → Option Directory
  | .boot b => b.apply? a
  | .gap p g => do
    let x ← a p
    let y ← g.run p x
    return fun q => if q = p then some y else a q

def run (a : Directory) (log : List Event) := log.foldlM step a

def pick (p : Nat) : Event → Option Part
  | .boot b => (b.index p).map fun i => .boot (b.visit i)
  | .gap q g => if p = q then some (.gap g) else none

def parts (p : Nat) (log : List Event) := log.filterMap (pick p)

/-- A joint check uses a single approved book and a bijection between
its enabled slots and the selected principals. -/
structure Checked (b : Boot) (a z : Directory) (h : Header) (m n : Book) (u : State) : Prop where
  start : start? b.header b.initial = some (h,m)
  slots : b.seats.map Prod.fst = Sys.KResident.owners h.enabled
  distinct : (b.seats.map Prod.snd).Nodup
  present : ∀ i p, (i,p) ∈ b.seats → ∃ x, a p = some x ∧ m.lookup i = some x
  paid : Approved h h.start m b.turns u n
  result : z = b.update a n

#print axioms read?
#print axioms Boot.apply?
#print axioms run
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
