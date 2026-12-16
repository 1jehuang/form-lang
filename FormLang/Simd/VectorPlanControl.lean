import FormLang.Simd.VectorPlanGroup
import FormLang.Simd.RelocationImage

/-!
# Scalar fields and branch admission after grouping

The raw field guards below expose, in particular, the rejected aliases of
`Isa.decode1`. Resolution imposes a separate, exact condition: every old
target must be a noninitial row boundary, possibly the terminal. A valid
jump may cross any number of reservations and scalar expansions.
-/
namespace FormLang.Simd.Relocation.VectorPlan

variable {p : List Row} {i op d a b : Nat} {r : Row} {ws image : List Nat}

/-- The local, width-independent checks on scalar input cells. `d = 1,
a = 0` for a jump also fails the later strict backward check. -/
def ScalarGuards (op d a b : Nat) : Prop :=
  match op with
  | 0 => d ≤ 26 ∧ a < 2^64 ∧ b = 0
  | 1 | 2 => d ≤ 26 ∧ a ≤ 26 ∧ b ≤ 26
  | 3 | 4 => d ≤ 26 ∧ a ≤ 26 ∧ b = 0
  | 5 => d = 0 ∧ a = 0 ∧ b = 0
  | 6 => d ≤ 26 ∧ a = 0 ∧ b ≤ 16384
  | 7 => b = 0 ∧ a ≤ 16384 ∧ (d = 0 ∨ d = 1 ∧ 0 < a)
  | _ => False

theorem scalar_guards_iff : (∃ ins, operands ins = true ∧ Isa.encode ins = [op,d,a,b]) ↔
    ScalarGuards op d a b := by
  constructor
  · rintro ⟨ins, ok, eq⟩
    cases ins with
    | basic x =>
      cases x <;> cases eq <;> simp [operands, ScalarGuards] at ok ⊢ <;> exact ok
    | bz r off =>
      cases eq
      obtain ⟨small, pos, bound⟩ := (operands_bz _ _).mp ok
      simp [ScalarGuards, Isa.encInt, pos, small]; omega
    | jmp off =>
      cases eq
      have bound := (operands_jmp _).mp ok
      by_cases pos : 0 ≤ off <;> simp [ScalarGuards, Isa.encInt, pos] <;> omega
  · unfold ScalarGuards
    split
    · rintro ⟨hd, ha, rfl⟩; exact ⟨.basic (.li d a), decide_eq_true ⟨hd, ha⟩, rfl⟩
    · intro h; exact ⟨.basic (.add d a b), decide_eq_true h, rfl⟩
    · intro h; exact ⟨.basic (.sub d a b), decide_eq_true h, rfl⟩
    · rintro ⟨hd, ha, rfl⟩; exact ⟨.basic (.ld d a), decide_eq_true ⟨hd, ha⟩, rfl⟩
    · rintro ⟨hd, ha, rfl⟩; exact ⟨.basic (.st d a), decide_eq_true ⟨hd, ha⟩, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨.basic .fence, rfl, rfl⟩
    · rintro ⟨hd, rfl, hb⟩
      exact ⟨.bz d b, (operands_bz _ _).mpr (by omega), by simp [Isa.encode, Isa.encInt]⟩
    · rintro ⟨rfl, bound, rfl | ⟨rfl, pos⟩⟩
      · exact ⟨.jmp a, (operands_jmp _).mpr (by omega), by simp [Isa.encode, Isa.encInt]⟩
      · exact ⟨.jmp (-(a : Int)), (operands_jmp _).mpr (by omega),
          by simp [Isa.encode, Isa.encInt, Nat.ne_of_gt pos]⟩
    · exact False.elim

/-- The guards hold for the exact fields, including unused ones, of every
accepted scalar record, not just the records reachable after branching. -/
theorem scalar_guards (hit : admit ws image = some p) (hi : i < (reserve p).length) :
    ScalarGuards image[4*i]! image[4*i+1]! image[4*i+2]! image[4*i+3]! := by
  obtain ⟨_, fields, _, rfl, _⟩ := admit_iff.mp hit
  rw [← scalar_guards_iff]
  refine ⟨(reserve p)[i], fields _ (List.getElem_mem hi), ?_⟩
  have head := Isa.assemble_get _ _ 0 hi (by decide)
  rw [Nat.add_zero] at head
  rw [head, Isa.assemble_get _ _ 1 hi (by decide),
    Isa.assemble_get _ _ 2 hi (by decide), Isa.assemble_get _ _ 3 hi (by decide)]
  obtain ⟨op, d, a, b, eq⟩ := Isa.encode_eq (reserve p)[i]
  rw [eq]; rfl

/-- The input branch uses a signed displacement in *reserved* PCs. -/
def Target (p : List Row) (i : Nat) : Row → Prop
  | .scalar (.bz _ off) | .scalar (.jmp off) =>
    ∃ j, 0 < j ∧ j ≤ p.length ∧ (oldPC p i : Int) + off = oldPC p j
  | _ => True

def Edges (p : List Row) : Prop := ∀ i r, p[i]? = some r → Target p i r

private theorem row_iff (ok : Valid p) (fields : ∀ ins ∈ reserve p, operands ins = true)
    (size : (reserve p).length ≤ 16384) (src : p[i]? = some r) :
    (compactRow p i r).isSome = true ↔ Target p i r := by
  have hi := (List.getElem?_eq_some_iff.mp src).choose
  cases r with
  | vector => exact iff_of_true rfl trivial
  | scalar ins =>
    have good := fields ins (List.mem_iff_getElem?.mpr ⟨_, reserve_scalar src⟩)
    cases ins with
    | basic x =>
      have ne : x ≠ .fence := fun e => ok.no_fence
        (List.mem_iff_getElem?.mpr ⟨_, by rw [e] at src; exact src⟩)
      cases x <;> first | contradiction | exact iff_of_true rfl trivial
    | bz r off =>
      obtain ⟨small, pos, _⟩ := (operands_bz _ _).mp good
      rw [← Int.toNat_of_nonneg pos]
      exact compact_edge_iff (e := .cond ⟨r, by omega⟩) (m := off.toNat) size hi (by simp [Edge.back])
    | jmp off =>
      by_cases pos : 0 ≤ off
      · rw [← Int.toNat_of_nonneg pos]
        exact compact_edge_iff (e := .jump false) (m := off.toNat) size hi (by simp [Edge.back])
      · rw [show off = -(((-off).toNat : Nat) : Int) by omega]
        exact compact_edge_iff (e := .jump true) (m := (-off).toNat) size hi (by omega)

private theorem all_some {α : Type} {xs : List (Option α)} (ok : ∀ x ∈ xs, x.isSome = true) :
    ∃ ys : List α, xs = ys.map some := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp ok.1
    obtain ⟨ys, rfl⟩ := ih ok.2
    exact ⟨y :: ys, rfl⟩

/-- No success premise for either branch-resolution pass. -/
theorem compact_iff_edges (hit : admit ws image = some p) :
    (compact p).isSome = true ↔ Edges p := by
  obtain ⟨ok, fields, _, rfl, cap⟩ := admit_iff.mp hit
  have size := (Relocation.capacities cap).2.1
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨image, out⟩ i r src
    obtain ⟨row, _, emit⟩ := compact_at out src
    exact (row_iff ok fields size src).mp (Option.isSome_iff_exists.mpr ⟨_, emit⟩)
  · intro edges
    apply Exists.imp (fun _ => compact_iff.mpr)
    apply all_some
    intro row member
    obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp member
    rw [List.getElem?_mapIdx] at slot
    obtain ⟨r, src, rfl⟩ := Option.map_eq_some_iff.mp slot
    exact (row_iff ok fields size src).mpr (edges i r src)

/-- Complete two-stream success criterion in terms of legal fields,
canonical encodings and boundary arithmetic only. -/
theorem accepted_iff : ((admit ws image).bind compact).isSome = true ↔
    ∃ p, Valid p ∧ (∀ ins ∈ reserve p, operands ins = true) ∧ ws = cells p ∧
      image = Isa.assemble (reserve p) ∧ image.length ≤ 65536 ∧ Edges p := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨out, hit⟩
    obtain ⟨p, admitted, done⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ok, fields, plan, scalar, size⟩ := admit_iff.mp admitted
    exact ⟨p, ok, fields, plan, scalar, size,
      (compact_iff_edges admitted).mp (Option.isSome_iff_exists.mpr ⟨out, done⟩)⟩
  · rintro ⟨p, ok, fields, plan, scalar, size, edges⟩
    have hit := admit_iff.mpr ⟨ok, fields, plan, scalar, size⟩
    rw [hit, Option.bind_some, ← Option.isSome_iff_exists]
    exact (compact_iff_edges hit).mpr edges

end FormLang.Simd.Relocation.VectorPlan
