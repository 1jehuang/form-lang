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

def classify (k : Kernel.Image) : Nat → Kind :=
  let tab := Std.HashMap.ofList (entries k)
  fun q => kind (tab.getD q "")

private def indexed (k : Kernel.Image) : Site → Nat → Bool :=
  let tab := Std.HashSet.ofList (entries k)
  fun s q => match s.owner with
    | "elfObject" => tab.contains (q, "elfObject")
    | "spWalk" => tab.contains (q, "spWalk")
    | "evScan" => tab.contains (q, "fdReady")
    | _ => false

private theorem indexed_eq (k : Kernel.Image) (s : Site) (q : Nat) :
    indexed k s q = StackRank.cut k s q := by
  have lookup (name : String) : (Std.HashSet.ofList (entries k)).contains (q, name) =
      (k.sites.any fun t => t.pc == q && t.owner == name && (t.stmt matches .enter _ _)) := by
    apply Bool.eq_iff_iff.mpr
    simp [entries, List.mem_map,
      and_assoc, and_comm, and_left_comm]
  simp only [indexed, StackRank.cut, lookup]
  rfl

private instance (a b : Kind) : Decidable (Edge a b) := by unfold Edge; infer_instance

private def valid (tab : Nat → Kind) (cut : Site → Nat → Bool) (s : Site) : Bool :=
  match s.stmt with
  | .enter _ _ => decide (tab s.pc = kind s.owner)
  | .call q _ => decide (Edge (kind s.owner) (tab q) ∧ cut s q = charge (kind s.owner) (tab q))
  | _ => true

def accept (k : Kernel.Image) : Bool :=
  k.sites.all (valid (classify k) (indexed k))

theorem names {k : Kernel.Image} (ok : accept k = true) {d : Site} {a n}
    (hd : d ∈ k.sites) (ent : d.stmt = .enter a n) : classify k d.pc = kind d.owner := by
  have h := List.all_eq_true.mp ok d hd
  simpa only [valid, ent, decide_eq_true_eq] using h

theorem sound {k : Kernel.Image} (ok : accept k = true) {s : Site} {q : Nat} {vs : List Val}
    (hs : s ∈ k.sites) (st : s.stmt = .call q vs) {d : Site} {a n}
    (hd : d ∈ k.sites) (od : d.owner = s.owner) (ent : d.stmt = .enter a n) :
    Edge (classify k d.pc) (classify k q) ∧
    StackRank.cut k s q = charge (classify k d.pc) (classify k q) := by
  rw [names ok hd ent, od]
  have h := List.all_eq_true.mp ok s hs
  simpa only [valid, st, decide_eq_true_eq, indexed_eq] using h

end FormLang.Machine.DepthGraph
