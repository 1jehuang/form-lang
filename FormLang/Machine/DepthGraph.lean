import FormLang.Machine.StackRank

namespace FormLang.Machine.DepthGraph
open Proc

inductive Kind where
  | outer | leaf | walk | elf | scan | fd | event
  deriving DecidableEq, BEq, Repr

def Edge (a b : Kind) : Prop :=
  a = .outer ∨ b = .leaf ∨ (a = .walk ∧ b = .walk) ∨ (a = .elf ∧ b = .elf) ∨
    (a = .scan ∧ b = .fd) ∨ (a = .fd ∧ b = .event) ∨ (a = .event ∧ b = .scan)

def charge (a b : Kind) : Bool :=
  (a == .walk && b == .walk) || (a == .elf && b == .elf) || (a == .scan && b == .fd)

def kind (owner : String) : Kind :=
  match owner with
  | "spWalk" => .walk
  | "elfObject" => .elf
  | "evScan" => .scan
  | "fdReady" => .fd
  | "eventReady" => .event
  | "cloneCall" | "eventCall" | "kernelStart" | "kernelTrap" | "linuxCall"
  | "loadExec" | "pollArray" | "pollCall" | "pollSets" | "replaceCall"
  | "signalDispatch" | "signalFault" | "signalRequest" | "spBuild" | "spaceClone"
  | "spaceDrop" | "spaceNew" | "taskInit" | "taskRetire" | "taskSchedule" => .outer
  | _ => .leaf

private def entries (k : Kernel.Image) :=
  (k.sites.filter fun t => t.stmt matches .enter _ _).map fun t => (t.pc, t.owner)

private def byPC (tab : Std.HashMap Nat String) (q : Nat) := kind (tab.getD q "")

def classify (k : Kernel.Image) : Nat → Kind := byPC (Std.HashMap.ofList (entries k))

private def lookup (tab : Std.HashSet (Nat × String)) (s : Site) (q : Nat) : Bool :=
  match s.owner with
    | "elfObject" => tab.contains (q, "elfObject")
    | "spWalk" => tab.contains (q, "spWalk")
    | "evScan" => tab.contains (q, "fdReady")
    | _ => false

private def indexed (k : Kernel.Image) : Site → Nat → Bool :=
  lookup (Std.HashSet.ofList (entries k))

private theorem indexed_eq (k : Kernel.Image) (s : Site) (q : Nat) :
    indexed k s q = StackRank.cut k s q := by
  have hit (name : String) : (Std.HashSet.ofList (entries k)).contains (q, name) =
      (k.sites.any fun t => t.pc == q && t.owner == name && (t.stmt matches .enter _ _)) := by
    apply Bool.eq_iff_iff.mpr
    simp [entries, List.mem_map,
      and_assoc, and_comm, and_left_comm]
  simp only [indexed, lookup, StackRank.cut, hit]
  rfl

private instance (a b : Kind) : Decidable (Edge a b) := by unfold Edge; infer_instance

/-- Live scalar data carried by a suspended recursion edge. The slots being
read by its source-level ranking must actually lie in that caller frame. -/
def locals : Kind → Nat
  | .walk => 13
  | .elf | .event => 3
  | _ => 0

private def valid (tab : Nat → Kind) (cut : Site → Nat → Bool) (s : Site) : Bool :=
  match s.stmt with
  | .enter _ n => decide (tab s.pc = kind s.owner ∧ locals (kind s.owner) ≤ n)
  | .call q _ => decide (Edge (kind s.owner) (tab q) ∧ cut s q = charge (kind s.owner) (tab q))
  | _ => true

def accept (k : Kernel.Image) : Bool :=
  -- Keep both indexes outside the site traversal, including under lean --run.
  let es := entries k
  let pcs := Std.HashMap.ofList es
  let pairs := Std.HashSet.ofList es
  k.sites.all (valid (byPC pcs) (lookup pairs))

theorem names {k : Kernel.Image} (ok : accept k = true) {d : Site} {a n}
    (hd : d ∈ k.sites) (ent : d.stmt = .enter a n) : classify k d.pc = kind d.owner := by
  have h : valid (classify k) (indexed k) d = true := List.all_eq_true.mp ok d hd
  rw [valid,ent,decide_eq_true_eq] at h
  exact h.1

theorem slots {k : Kernel.Image} (ok : accept k = true) {d : Site} {a n}
    (hd : d ∈ k.sites) (ent : d.stmt = .enter a n) : locals (kind d.owner) ≤ n := by
  have h : valid (classify k) (indexed k) d = true := List.all_eq_true.mp ok d hd
  rw [valid,ent,decide_eq_true_eq] at h
  exact h.2

theorem sound {k : Kernel.Image} (ok : accept k = true) {s : Site} {q : Nat} {vs : List Val}
    (hs : s ∈ k.sites) (st : s.stmt = .call q vs) {d : Site} {a n}
    (hd : d ∈ k.sites) (od : d.owner = s.owner) (ent : d.stmt = .enter a n) :
    Edge (classify k d.pc) (classify k q) ∧
    StackRank.cut k s q = charge (classify k d.pc) (classify k q) := by
  rw [names ok hd ent, od]
  have h : valid (classify k) (indexed k) s = true := List.all_eq_true.mp ok s hs
  simpa only [valid, st, decide_eq_true_eq, indexed_eq] using h

end FormLang.Machine.DepthGraph
