import FormLang.Stage2.NamedVectorImage
import FormLang.Simd.VectorPlanControl

/-!
# No branch can enter setup or the interior of a reservation

A named target is a source boundary. Short comparison gates additionally
use unnamed `+2` destinations, always inside or just after their own
all-scalar block. Both cases are proved for every emitted row, not only
for the branches that some execution happens to take.
-/
namespace FormLang.Stage2.NamedVector
open Isa
open NamedControl (Cmd edge gate)
open Simd.Relocation (Row reserve oldPC compact)
open Simd.Relocation.VectorPlan (Edges Target)

variable {n k : Nat} {p : Program} {image xs ys : List Row}

def Boundary (image : List Row) (x : Int) : Prop :=
  ∃ j, 0 < j ∧ j ≤ image.length ∧ x = oldPC image j

private theorem boundary (pre post : List Row) (atBlock : image = pre ++ post) (pos : 0 < pre.length) :
    Boundary image (reserve pre).length := by
  subst image
  exact ⟨pre.length, pos, by simp, by simp [oldPC]⟩

/-- No label is allowed to target the first setup instruction. The
one-past-end position is allowed, even for a forward jump. -/
theorem Checked.target {x : NamedParse.Bytes} (ok : Checked p) (used : x ∈ references p.body) :
    Boundary p.image (p.target x) := by
  obtain ⟨pre, post, eq⟩ := List.mem_iff_append.mp ((label_mem x).mp (ok.bound x used))
  let before := Row.vector (.init p.groups.length) :: p.render p.entry pre
  have len : (reserve before).length = p.entry + size pre := by
    change (List.replicate p.entry (Instr.basic .fence) ++ reserve (p.render p.entry pre)).length = _
    rw [List.length_append, List.length_replicate, Program.render, reserved_length]
  rw [p.target_eq ok.distinct eq, ← len]
  apply boundary before (p.render (p.entry + size pre) (.control (.label x) :: post)) _ (by simp [before])
  rw [Program.image, eq, Program.render, emitFrom_append]; rfl

private def Aims (image : List Row) (k : Nat) : Row → Prop
  | .scalar (.bz _ d) | .scalar (.jmp d) => Boundary image (k + d)
  | _ => True

private def Routes (image : List Row) (k : Nat) : List Row → Prop
  | [] => True
  | r :: rest => Aims image k r ∧ Routes image (k + r.old.length) rest

private theorem Routes.append (first : Routes image k xs)
    (rest : Routes image (k + (reserve xs).length) ys) : Routes image k (xs ++ ys) := by
  induction xs generalizing k with
  | nil => exact rest
  | cons r xs ih =>
    rw [Routes] at first
    change Routes image (k + (r.old ++ reserve xs).length) ys at rest
    rw [List.length_append, ← Nat.add_assoc] at rest
    exact ⟨first.1, ih first.2 rest⟩

private theorem Routes.get {i : Nat} {r : Row} (h : Routes image k xs) (src : xs[i]? = some r) :
    Aims image (k + oldPC xs i) r := by
  induction xs generalizing i k with
  | nil => contradiction
  | cons x xs ih =>
    rw [Routes] at h
    cases i with
    | zero => cases src; exact h.1
    | succ i =>
      have step : oldPC (x :: xs) (i+1) = x.old.length + oldPC xs i := by
        simp [oldPC, reserve]
      rw [step, ← Nat.add_assoc]; exact ih h.2 src

private theorem routes_basic (bs : List Basic) (k : Nat) :
    Routes image k (bs.map fun b => Row.scalar (.basic b)) := by
  induction bs generalizing k with
  | nil => trivial
  | cons b bs ih => exact ⟨trivial, ih _⟩

private theorem jump {t : Nat} (land : Boundary image t) :
    Routes image k [.scalar (edge k t)] := by
  change Boundary image ((k : Int) + ((t : Int) - k)) ∧ True
  rw [show (k : Int) + ((t : Int) - k) = t by omega]; exact ⟨land, trivial⟩

private theorem comparison (bs : List Basic) (inv : Bool) (r t : Nat) (land : Boundary image t)
    (within : ∀ j, j ≤ bs.length + (gate inv r).length + 1 → Boundary image (↑(k+j) : Int)) :
    let fixed := bs.map Instr.basic ++ gate inv r
    Routes image k ((fixed ++ [edge (k + fixed.length) t]).map Row.scalar) := by
  dsimp only
  rw [List.append_assoc, List.map_append, List.map_map, List.length_append, List.length_map]
  apply (routes_basic bs k).append
  rw [reserve_basic, List.length_map]
  have two : Boundary image (((k + bs.length : Nat) : Int) + 2) := by
    rw [show ((k + bs.length : Nat) : Int) + 2 = (↑(k + (bs.length+2)) : Int) by omega]
    exact within _ (by cases inv <;> simp [gate] <;> omega)
  cases inv with
  | false =>
    rw [show k + (bs.length + (gate false r).length) = k + bs.length + 1 by simp [gate, Nat.add_assoc]]
    exact ⟨two, jump land⟩
  | true =>
    have three : Boundary image (((k + bs.length + 1 : Nat) : Int) + 2) := by
      rw [show ((k + bs.length + 1 : Nat) : Int) + 2 = (↑(k + (bs.length+3)) : Int) by omega]
      exact within _ (by simp [gate, Nat.add_assoc])
    rw [show k + (bs.length + (gate true r).length) = k + bs.length + 1 + 1 by simp [gate, Nat.add_assoc]]
    exact ⟨two, three, jump land⟩

private theorem control (c : Cmd n) (addr : NamedParse.Bytes → Nat)
    (land : ∀ x, c.uses = some x → Boundary image (addr x))
    (within : ∀ j, j ≤ c.width → Boundary image (↑(k+j) : Int)) :
    Routes image k ((c.emit addr k).map Row.scalar) := by
  cases c with
  | label => trivial
  | jump x => exact jump (land x rfl)
  | scalar l =>
    change Routes image k ((l.expand.code.map Instr.basic).map Row.scalar)
    rw [List.map_map]; exact routes_basic _ _
  | branch test x =>
    apply comparison _ _ _ _ (land x rfl)
    simpa only [Cmd.width, Cmd.fixed, Cmd.uses, Option.isSome_some, ↓reduceIte,
      NamedControl.Test.fixed, List.length_append, List.length_map] using within

/-- All positions from entry through fall-through of an ordinary
command are valid compact boundaries, not just positions with labels. -/
private theorem scalar_block (pre post : List Row) (code : List Instr)
    (split : image = pre ++ (code.map Row.scalar ++ post)) (pos : 0 < pre.length)
    (j : Nat) (bound : j ≤ code.length) : Boundary image (↑((reserve pre).length + j) : Int) := by
  let first := pre ++ (code.take j).map Row.scalar
  have len : (reserve first).length = (reserve pre).length + j := by
    rw [reserve_append, List.length_append, reserve_scalar, List.length_take, Nat.min_eq_left bound]
  rw [← len]
  apply boundary first ((code.drop j).map Row.scalar ++ post) _ (by simp [first]; omega)
  simp only [split, first, List.append_assoc]
  rw [← List.append_assoc ((code.take j).map Row.scalar), ← List.map_append, List.take_append_drop]

private theorem suffix (ok : Checked p) (ss : List (Stmt p.scalars.length p.groups.length))
    (inside : ∀ s ∈ ss, s ∈ p.body) (pre : List Row) (pos : 0 < pre.length)
    (len : (reserve pre).length = k) (split : p.image = pre ++ p.render k ss) :
    Routes p.image k (p.render k ss) := by
  unfold Program.render at split ⊢
  induction ss generalizing pre k with
  | nil => trivial
  | cons s ss ih =>
    rw [emitFrom] at split ⊢
    rw [List.forall_mem_cons] at inside
    apply Routes.append
    · cases s with
      | vector a =>
        rw [Stmt.emit]; exact (routes_basic _ _).append ⟨trivial, trivial⟩
      | control c =>
        rw [Stmt.emit] at split ⊢
        apply control
        · intro x use; exact ok.target (List.mem_filterMap.mpr ⟨_, inside.1, use⟩)
        · intro j bound
          have h := scalar_block _ _ _ split pos j (by rw [c.length_emit]; exact bound)
          rw [len] at h; exact h
    · rw [Stmt.reserved]
      rw [← List.append_assoc] at split
      exact ih inside.2 _ (by rw [List.length_append]; omega)
        (by rw [reserve_append, List.length_append, len, Stmt.reserved]) split

theorem Checked.edges (ok : Checked p) : Edges p.image := by
  have all : Routes p.image 0 p.image := by
    refine ⟨trivial, ?_⟩
    rw [Nat.zero_add, Row.old, List.length_replicate]
    apply suffix (k := p.entry) ok p.body (fun _ h => h) [.vector (.init p.groups.length)] (by simp)
    · simp [reserve, Row.old, Simd.Relocation.Plan.width, Program.entry]
    · rfl
  intro i r src
  have h := all.get src
  rw [Nat.zero_add] at h
  cases r with
  | vector => trivial
  | scalar ins => cases ins <;> exact h

theorem compact_success (ok : lower p = some image) : ∃ out, compact image = some out := by
  apply Option.isSome_iff_exists.mp
  rw [Simd.Relocation.VectorPlan.compact_iff_edges (admit ok)]
  obtain ⟨checked, _, rfl⟩ := lower_iff.mp ok
  exact checked.edges

end FormLang.Stage2.NamedVector
