import FormLang.Machine.ObjectAbi
import FormLang.Machine.ObjectMap
import FormLang.Machine.ObjectElf
import FormLang.Machine.ObjectFetch

/-! Whole scalar objects: the decoder, not a proposed layout, drives execution.
Validate the prologue, every source row (also unreachable ones), both edges
of conditional branches, the return moves, stack restoration, and final RET.
The table builder and allocator supply *untrusted* hints to a checked pass. -/
namespace FormLang.Machine.Obj
open Isa Proc
abbrev Bytes := Array UInt8
abbrev Locations := Nat → Nat

/-- An out-of-bounds instruction or target does not manufacture a step.
RET is an exit and not an ordinary step. Addresses here are text-relative. -/
def branch (pc : Nat) (d : Int) (t : HW) : Option (Nat × HW) :=
  if 0 ≤ (pc : Int) + d then some (((pc : Int) + d).toNat,t) else none

def step (file : Bytes) (pc : Nat) (t : HW) : Option (Nat × HW) := do
  let (node,q) ← ObjectFetch.fetch file pc
  match node with
  | .op i => some (q,exec t i)
  | .ret => none
  | .jump d => branch q d t
  | .jz d => if t.zf then branch q d t else some (q,t)

def run (file : Bytes) : Nat → Nat → HW → Option (Nat × HW)
  | 0,pc,t => some (pc,t)
  | k+1,pc,t => (step file pc t).bind fun (q,u) => run file k q u

def Exit (file : Bytes) (pc : Nat) (t : HW) (n : Nat) (r : Word × HW) : Prop :=
  ∃ q u z, run file n pc t = some (q,u) ∧ ObjectFetch.fetch file q = some (.ret,z) ∧ u.ret = r

theorem run_add (file : Bytes) (n k pc : Nat) (t : HW) :
    run file (n+k) pc t = (run file n pc t).bind fun (q,u) => run file k q u := by
  induction n generalizing pc t with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step file pc t <;> simp [ih]

theorem consume {file n k pc t q u r} (start : run file n pc t = some (q,u))
    (stop : Exit file pc t k r) : n ≤ k ∧ Exit file q u (k-n) r := by
  obtain ⟨v,w,z,last,ret,e⟩ := stop
  by_cases le : n ≤ k
  · rw [← Nat.add_sub_of_le le,run_add,start] at last
    exact ⟨le, v,w,z,last,ret,e⟩
  · have l : k ≤ n := by omega
    rw [← Nat.add_sub_of_le l,run_add,last] at start
    cases a : n-k with
    | zero => omega
    | succ n => simp [a,run,step,ret] at start

def scan (file : Bytes) (pc : Nat) : List Uop → Option Nat
  | [] => some pc
  | i::is => match ObjectFetch.fetch file pc with
    | some (.op j,q) => if i = j then scan file q is else none
    | _ => none

theorem scanned {file p xs q} (h : scan file p xs = some q) (t : HW) :
    run file xs.length p t = some (q,linear t xs) := by
  induction xs generalizing p t with
  | nil => simp [scan] at h; simp [h,run,linear]
  | cons i is ih =>
    rw [scan] at h
    split at h <;> try contradiction
    rename_i j a e
    split at h <;> try contradiction
    subst j
    rw [List.length_cons,run,show step file p t = some (a,exec t i) by simp [step,e]]
    exact ih h _

def target (n pc : Nat) (d : Int) : Bool := 0 ≤ (pc : Int) + d && (pc : Int) + d ≤ n

def tailOK (file : Bytes) (l : Locations) (n pc b : Nat) (cond : Bool) (d : Int) : Bool :=
  target n pc d && match ObjectFetch.fetch file b with
  | some (.jump off,q) => !cond && q == l (pc+1) && (q : Int) + off == (l ((pc : Int) + d).toNat : Int)
  | some (.jz off,q) => cond && q == l (pc+1) && (q : Int) + off == (l ((pc : Int) + d).toNat : Int)
  | _ => false

def rowOK (file : Bytes) (m : Mode) (l : Locations) (n pc : Nat) (i : Instr) : Bool :=
  usedBy m i && match scan file (l pc) (ops m i) with
  | none => false
  | some b => match i with
    | .basic _ => b == l (pc+1)
    | .jmp d => tailOK file l n pc b false d
    | .bz _ d => tailOK file l n pc b true d

def rowsOK (file : Bytes) (m : Mode) (l : Locations) (n pc : Nat) : List Instr → Bool
  | [] => true
  | i::is => rowOK file m l n pc i && rowsOK file m l n (pc+1) is

def hasTail : Instr → Nat
  | .basic _ => 0
  | _ => 1

def cost (m : Mode) (i : Instr) := (ops m i).length + hasTail i

theorem cost_pos (m i) : 0 < cost m i := by
  cases i with
  | basic b => cases m <;> cases b <;> simp [cost,ops,regOps,spillOps,hasTail]
  | _ => simp [cost,hasTail]

/-- Entry generation depends only on GP, never on the incoming register contents. -/
def lead (m : Mode) (gp : Word) : List Uop :=
  prologue ⟨⟨fun _ => 0,fun _ => 0,false,false⟩,gp⟩ m

theorem lead_eq (c : Call) (m : Mode) : lead m c.gp = prologue c m := by cases m <;> rfl

def endOK (file : Bytes) (m : Mode) (o : Result) (p : Nat) :=
  match scan file p (epilogue m o) with
  | some b => decide (ObjectFetch.fetch file b = some (Node.ret,file.size))
  | none => false

def validWith (file : Bytes) (C : List Instr) (header : List Uop) (m : Mode) (o : Result)
    (l : Locations) :=
  ObjectMap.good m && legal m o && (scan file 0 header == some (l 0)) &&
    rowsOK file m l C.length 0 C && endOK file m o (l C.length)

def valid (file : Bytes) (C : List Instr) (gp : Word) (m : Mode) (o : Result) (l : Locations) :=
  validWith file C (lead m gp) m o l

def advanceBytes (file : Bytes) : Nat → Nat → Option Nat
  | 0, p => some p
  | n+1, p => do
    let (_,q) ← ObjectFetch.fetch file p
    advanceBytes file n q

def walkTable (file : Bytes) (m : Mode) : List Instr → Nat → Array Nat → Option (Array Nat)
  | [], _, a => some a
  | i::is, p, a => do
    let q ← advanceBytes file (cost m i) p
    walkTable file m is q (a.push q)

/-- Locate rows in one forward pass, starting at the decoded end of the header. -/
def positionsWith (file : Bytes) (C : List Instr) (m : Mode) (header : List Uop) : Option Locations := do
  let start ← scan file 0 header
  let a ← walkTable file m C start #[start]
  return fun k => a[k]?.getD file.size

def positions (file : Bytes) (C : List Instr) (m : Mode) (gp : Word) : Option Locations :=
  positionsWith file C m (lead m gp)

def accept (obj : ByteArray) (sym : String) (C : List Instr) (gp : Word) (o : Result) : Bool :=
  match ObjectElf.read sym obj with
  | none => false
  | some file =>
    let m := ObjectMap.assign C o.regs
    match positions file C m gp with
    | none => false
    | some l => valid file C gp m o l

theorem accepted {obj sym C gp o} (ok : accept obj sym C gp o = true) :
    ∃ file l, ObjectElf.read sym obj = some file ∧
      valid file C gp (ObjectMap.assign C o.regs) o l = true := by
  unfold accept at ok
  cases e : ObjectElf.read sym obj with
  | none => rw [e] at ok; contradiction
  | some file =>
    rw [e] at ok
    cases a : positions file C (ObjectMap.assign C o.regs) gp with
    | none => simp only [a, Bool.false_eq_true] at ok
    | some l => exact ⟨file,l,rfl,by simpa only [a] using ok⟩

end FormLang.Machine.Obj
