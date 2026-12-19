import FormLang.Machine.Object

namespace FormLang.Machine.ObjectMap
open FormLang.Machine.Obj FormLang.Isa

private def scan (seen : Array Bool) : Instr → Array Bool
  | .basic b => (operands b).foldl (fun a i => a.setIfInBounds i true) seen
  | .bz i _ => seen.setIfInBounds i true
  | .jmp _ => seen

/-- Slot order matters even when the preferred owner is absent. -/
private def pool : List (Nat × Nat) :=
  [(0,7),(1,6),(2,2),(3,1),(4,8),(5,9),
   (16,0),(17,10),(18,11),(19,3),(20,5),(21,12)]

private def fill (homes : Array Nat) : List Nat → List Nat → Mode
  | [], _ => .regs (fun i => homes[i]?.getD 16)
  | _ :: _, [] => .spill
  | i :: is, x :: xs => fill (homes.setIfInBounds i x) is xs

/-- For decoded rows and validated returns. A sole non-argument result
owns RAX. Its old slot, if any, now prefers r16. -/
private def allocate (choices : List (Nat × Nat)) (C : List Instr) (returns : List Nat) : Mode :=
  let seen := C.foldl scan (Array.replicate 27 false)
  let result := match returns with
    | [r] => if r ≥ 6 then r else 16
    | _ => 16
  let slots := choices.map fun (i,x) =>
    (if i == 16 then result else if i == result then 16 else i, x)
  let pinned := slots.foldl (fun a (i,x) =>
    if seen[i]?.getD false then a.setIfInBounds i x else a) (Array.replicate 27 16)
  let free := slots.filterMap fun (i,x) => if seen[i]?.getD false then none else some x
  let pending := (List.range 27).filter fun i => seen[i]?.getD false && pinned[i]?.getD 16 == 16
  fill pinned pending free

def assign := allocate pool

/-- RDX supplies the arena address and is not available as a register home. -/
def runtime := allocate (pool.filter fun slot => slot.1 != 2)

private def active (h : Homes) := (List.range 27).filter (used h)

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
example : sample [16,22,17,6] 22 = [6,0,10,7] := by decide
example : sample (List.range 13) 0 = [] := by decide

example : good (assign [.basic (.add 19 16 0), .bz 6 1] [19]) = true := by decide
example : good (.regs (fun _ => 7)) = false := by decide

end FormLang.Machine.ObjectMap
