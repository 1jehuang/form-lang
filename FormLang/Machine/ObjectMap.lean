import FormLang.Machine.Object

namespace FormLang.Machine.ObjectMap
open FormLang.Machine.Obj FormLang.Isa

def scan (seen : Array Bool) : Instr → Array Bool
  | .basic b => (operands b).foldl (fun a i => a.setIfInBounds i true) seen
  | .bz i _ => seen.setIfInBounds i true
  | .jmp _ => seen

/-- Slot order matters even when the preferred owner is absent. -/
def pool : List (Nat × Nat) :=
  [(0,7),(1,6),(2,2),(3,1),(4,8),(5,9),
   (16,0),(17,10),(18,11),(19,3),(20,5),(21,12)]

def fill (homes : Array Nat) : List Nat → List Nat → Mode
  | [], _ => .regs (fun i => homes[i]?.getD 16)
  | _ :: _, [] => .spill
  | i :: is, x :: xs => fill (homes.setIfInBounds i x) is xs

def seen (C : List Instr) := C.foldl scan (Array.replicate 27 false)

def result : List Nat → Nat
  | [r] => if r ≥ 6 then r else 16
  | _ => 16

def swap (r i : Nat) := if i == 16 then r else if i == r then 16 else i

private def insert (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y::ys => if x.1 ≤ y.1 then x::y::ys else y::insert x ys

private theorem insert_perm (x : Nat × Nat) (xs : List (Nat × Nat)) :
    (insert x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [insert]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

/-- homes.form swaps hardware preferences, then walks ISA slots in order.
Reorder the owners after the swap: if r16 is absent, the old result home
must be the first vacant non-argument slot, not the last. A result outside
this pool is seen, hence pinned and never vacant. -/
def slots (choices : List (Nat × Nat)) (r : Nat) :=
  (choices.map fun s => (swap r s.1,s.2)).foldr insert []

theorem slots_perm (choices : List (Nat × Nat)) (r : Nat) :
    (slots choices r).Perm (choices.map fun s => (swap r s.1,s.2)) := by
  unfold slots
  induction choices with
  | nil => exact .nil
  | cons s ss ih =>
    rw [List.map_cons, List.foldr_cons]
    exact (insert_perm _ _).trans (ih.cons _)

def lookup (a : Array Nat) : Homes := fun i => a[i]?.getD 16

def pin (v : Array Bool) (ss : List (Nat × Nat)) :=
  ss.foldl (fun a s => if v[s.1]?.getD false then a.setIfInBounds s.1 s.2 else a)
    (Array.replicate 27 16)

def vacant (v : Array Bool) (ss : List (Nat × Nat)) :=
  ss.filterMap fun s => if v[s.1]?.getD false then none else some s.2

def pending (v : Array Bool) (a : Array Nat) :=
  (List.range 27).filter fun i => v[i]?.getD false && lookup a i == 16

/-- A sole non-argument result owns RAX. Its old slot, if any, prefers r16. -/
def allocate (choices : List (Nat × Nat)) (C : List Instr) (returns : List Nat) : Mode :=
  let v := seen C
  let ss := slots choices (result returns)
  let a := pin v ss
  fill a (pending v a) (vacant v ss)

def assign := allocate pool

/-- RDX supplies the arena address and is not available as a register home. -/
def runtime := allocate (pool.filter fun slot => slot.1 != 2)

def active (h : Homes) := (List.range 27).filter (used h)

private theorem mem_active {h : Homes} {i : Nat} (hi : used h i) : i ∈ active h := by
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by simp [used] at hi; exact hi.1.1), hi⟩

/-- At most 27 entries, independent of program length. -/
def good : Mode → Bool
  | .spill => true
  | .regs h =>
    let ids := active h
    ids.all fun i => (i >= 6 || h i == arg i) &&
      ids.all fun j => h i != h j || i == j

theorem good_sound {m : Mode} (ok : good m = true) : m.Good := by
  cases m with
  | spill => exact True.intro
  | regs h =>
    simp only [good, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ok
    constructor
    · intro i j hi hj eq
      exact ((ok i (mem_active hi)).2 j (mem_active hj)).resolve_left (fun ne => ne eq)
    · intro i hi lt
      exact (ok i (mem_active hi)).1.resolve_left (by omega)

private def sample (rs : List Nat) (r : Nat) : List Nat :=
  match assign (rs.map fun i => .basic (.li i 1)) [r] with
  | .regs h => rs.map h
  | .spill => []

example : sample [0,16,19,6] 19 = [7,3,0,6] := by decide
example : sample [0,1,2,3,4,5,6,19] 19 = [7,6,2,1,8,9,3,0] := by decide
example : sample [16,22,17,6] 22 = [6,0,10,7] := by decide
example : sample (List.range 13) 0 = [] := by decide

example : good (assign [.basic (.add 19 16 0), .bz 6 1] [19]) = true := by decide
example : good (.regs (fun _ => 7)) = false := by decide

end FormLang.Machine.ObjectMap
