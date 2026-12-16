import FormLang.Simd.RelocationLayout

/-!
# Four-cell vector plan records in `bootstrap/simd.form`

`Plan` already enforces physical register ranges. The plan declares a
possibly smaller number of groups once, in the compulsory first record.
`decode` handles the other records, where `pc != 0` rules out another
setup. Its inputs are untrusted naturals, not pre-checked field types.
-/
namespace FormLang.Simd.Relocation

/-- A body record. Address and splat sources are scalar homes, *not*
indices into the declared vector bank. -/
def Plan.Valid (n : Nat) : Plan → Prop
  | .init _ => False
  | .mov d a | .complement d a => d.val < n ∧ a.val < n
  | .splat d _ | .load d _ | .store d _ => d.val < n
  | .bin _ d a b => d.val < n ∧ a.val < n ∧ b.val < n

/-- A scalar fence cannot survive grouping as an ordinary instruction. -/
def Row.Valid (n : Nat) : Row → Prop
  | .scalar ins => ins ≠ .basic .fence
  | .vector v => v.Valid n

namespace VectorPlan

/-- Vector typing and `row > 1`, independent of the scalar operand,
capacity, branch destination and native payload checks. -/
def Valid (p : List Row) : Prop :=
  ∃ n tail, p = .vector (.init n) :: tail ∧ 0 < n ∧ n ≤ 16 ∧ tail ≠ [] ∧
    ∀ r ∈ tail, r.Valid n

variable {p : List Row} {v : Plan} {i n op d a b : Nat}

theorem Valid.init_bound (h : Valid p) (m : Nat) (mem : Row.vector (.init m) ∈ p) : m ≤ 16 := by
  obtain ⟨n, tail, rfl, _, bound, _, body⟩ := h
  rcases List.mem_cons.mp mem with eq | inside
  · cases eq; exact bound
  · exact False.elim (body _ inside)

theorem Valid.groups (h : Valid p) (src : p[i]? = some (.vector v)) :
    ∀ m, v = .init m → m ≤ 16 := by
  rintro m rfl
  exact h.init_bound m (List.mem_iff_getElem?.mpr ⟨i, src⟩)

theorem Valid.no_fence (h : Valid p) : Row.scalar (.basic .fence) ∉ p := by
  obtain ⟨n, tail, rfl, _, _, _, body⟩ := h
  intro mem
  rcases List.mem_cons.mp mem with eq | inside
  · contradiction
  · exact body _ inside rfl

/-- Only called for tags in the closed interval 22..29. -/
private def binary : Nat → Bin
  | 22 => .add | 23 => .sub | 24 => .mul | 25 => .band
  | 26 => .bor | 27 => .bxor | 28 => .shl | _ => .shr

private theorem binary_cells (lo : 22 ≤ op) (hi : op ≤ 29) (d a b : Reg) :
    (Plan.bin (binary op) d a b).cells = [op, d.val, a.val, b.val] := by
  have : op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 ∨ op = 27 ∨ op = 28 ∨ op = 29 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem binary_tag (f : Bin) (d a b : Reg) :
    ∃ op, (Plan.bin f d a b).cells = [op, d.val, a.val, b.val] ∧
      22 ≤ op ∧ op ≤ 29 ∧ binary op = f := by
  cases f <;> refine ⟨_, rfl, ?_⟩ <;> decide

/-- The `vector`, `binary`, `unary` checks for a noninitial row. We
recheck the global upper bound here so the decoder is total even when
called independently of the head. No masking of high bits. -/
abbrev Guards (n op d a b : Nat) : Prop :=
  17 ≤ op ∧ op ≤ 29 ∧ d < n ∧ n ≤ 16 ∧
    (if 22 ≤ op then b < n ∧ a < n else b = 0 ∧ (if op < 19 then a < n else a ≤ 26))

private def body (h : Guards n op d a b) : Plan :=
  let vd : Reg := ⟨d, Nat.lt_of_lt_of_le h.2.2.1 h.2.2.2.1⟩
  if hi : 22 ≤ op then
    have args := (ite_eq_left hi).mp h.2.2.2.2
    .bin (binary op) vd ⟨a, Nat.lt_of_lt_of_le args.2 h.2.2.2.1⟩
      ⟨b, Nat.lt_of_lt_of_le args.1 h.2.2.2.1⟩
  else
    have args := ((ite_eq_right hi).mp h.2.2.2.2).2
    if lo : op < 19 then
      let va : Reg := ⟨a, Nat.lt_of_lt_of_le ((ite_eq_left lo).mp args) h.2.2.2.1⟩
      if op = 17 then .mov vd va else .complement vd va
    else
      let home : Fin 27 := ⟨a, Nat.lt_succ_of_le ((ite_eq_right lo).mp args)⟩
      if op = 19 then .splat vd home else if op = 20 then .load vd home else .store vd home

def decode (n op d a b : Nat) : Option Plan :=
  if h : Guards n op d a b then some (body h) else none

/-- Exact rejection criterion without mentioning `Plan` or a decoder
inverse. In particular the unused fourth field is checked on tags 17..21. -/
theorem decode_guards : (decode n op d a b).isSome = true ↔ Guards n op d a b := by
  simp [decode]

private theorem decode_sound (hit : decode n op d a b = some v) :
    n ≤ 16 ∧ v.Valid n ∧ v.cells = [op, d, a, b] := by
  have h := decode_guards.mp (Option.isSome_iff_exists.mpr ⟨v, hit⟩)
  rw [decode, dite_eq_left h] at hit
  cases hit
  obtain ⟨lo, hi, hd, bound, args⟩ := h
  refine ⟨bound, ?_⟩
  dsimp only [body]
  split
  · rename_i bin
    rw [ite_eq_left bin] at args
    exact ⟨⟨hd, args.2, args.1⟩, binary_cells bin hi _ _ _⟩
  rename_i nonbin
  rw [ite_eq_right nonbin] at args
  obtain ⟨rfl, ha⟩ := args
  split
  · rename_i unary
    rw [ite_eq_left unary] at ha
    split <;> refine ⟨⟨hd, ha⟩, ?_⟩ <;> simp [Plan.cells] <;> omega
  split
  · exact ⟨hd, by simp [Plan.cells]; omega⟩
  split <;> refine ⟨hd, ?_⟩ <;> simp [Plan.cells] <;> omega

theorem decode_cells (bound : n ≤ 16) (ok : v.Valid n) :
    ∃ op d a b, v.cells = [op, d, a, b] ∧ decode n op d a b = some v := by
  cases v with
  | init => contradiction
  | bin f d a b =>
    obtain ⟨op, eq, lo, hi, tag⟩ := binary_tag f d a b
    obtain ⟨hd, ha, hb⟩ := ok
    exact ⟨_, _, _, _, eq, by
      simp [decode, Guards, body, show 17 ≤ op by omega, lo, hi, hd, ha, hb, bound, tag]⟩
  | mov | complement =>
    obtain ⟨hd, ha⟩ := ok
    refine ⟨_, _, _, _, rfl, ?_⟩
    simp [decode, Guards, body, hd, ha, bound]
  | splat d a | load d a | store d a =>
    change d.val < n at ok
    refine ⟨_, _, _, _, rfl, ?_⟩
    simp [decode, Guards, body, ok, bound, show a.val ≤ 26 by omega]

theorem decode_iff : decode n op d a b = some v ↔
    n ≤ 16 ∧ v.Valid n ∧ v.cells = [op, d, a, b] := by
  refine ⟨decode_sound, ?_⟩
  rintro ⟨bound, ok, fields⟩
  obtain ⟨_, _, _, _, eq, hit⟩ := decode_cells bound ok
  simp only [fields, List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := eq
  exact hit

end VectorPlan
end FormLang.Simd.Relocation
