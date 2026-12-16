import FormLang.Simd.VectorPlanRow
import FormLang.Stage2.HostPacking

/-!
# Exact SIMD plan streams

The vector prefix of the assembler output is a list of 64-bit cells, four
per instruction, *without* a count inside the prefix. `readWords` checks
this part independently. An init-only prefix can be paired with a scalar
body. The mixed-row count is checked later, not on the number of vectors.
-/
namespace FormLang.Simd.Relocation.VectorPlan
open Stage2.HostPacking Stage2.Artifact

variable {n op d a b : Nat} {ws : List Nat} {vs : List Plan} {bytes : Bytes}

/-- A complete plan with the initial declaration, irrespective of how many
scalar rows intervene between the vector reservations. -/
def Typed (vs : List Plan) : Prop :=
  ∃ n tail, vs = .init n :: tail ∧ 0 < n ∧ n ≤ 16 ∧ ∀ v ∈ tail, v.Valid n

def readTail (n : Nat) : List Nat → Option (List Plan)
  | [] => some []
  | op :: d :: a :: b :: rest => do
    let v ← decode n op d a b
    return v :: (← readTail n rest)
  | _ => none

/-- Check both the group-count guard and the two `init_width` zero fields.
No 1..3-cell suffix may be ignored at either end. -/
def readWords : List Nat → Option (List Plan)
  | 16 :: n :: 0 :: 0 :: rest =>
    if 0 < n ∧ n ≤ 16 ∧ 4 + rest.length ≤ 65536 then
      (readTail n rest).map (.init n :: ·)
    else none
  | _ => none

private theorem tail_sound (ok : readTail n ws = some vs) :
    (∀ v ∈ vs, v.Valid n) ∧ ws = vs.flatMap Plan.cells := by
  induction ws using readTail.induct generalizing vs with
  | case1 => cases ok; simp
  | case2 op d a b rest ih =>
    rw [readTail] at ok
    obtain ⟨v, hd, hit⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, more, cons⟩ := Option.bind_eq_some_iff.mp hit
    cases cons
    obtain ⟨_, valid, fields⟩ := decode_iff.mp hd
    obtain ⟨all, eq⟩ := ih more
    rw [List.forall_mem_cons, List.flatMap_cons, fields, eq]
    exact ⟨⟨valid, all⟩, rfl⟩
  | case3 t ne short =>
    unfold readTail at ok
    split at ok
    · exact False.elim (ne rfl)
    · exact False.elim (short _ _ _ _ _ rfl)
    · contradiction

theorem readTail_iff (bound : n ≤ 16) : readTail n ws = some vs ↔
    (∀ v ∈ vs, v.Valid n) ∧ ws = vs.flatMap Plan.cells := by
  refine ⟨tail_sound, ?_⟩
  rintro ⟨all, rfl⟩
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.forall_mem_cons] at all
    obtain ⟨op, d, a, b, eq, hit⟩ := decode_cells bound all.1
    simp [eq, readTail, hit, ih all.2]

theorem readWords_iff : readWords ws = some vs ↔
    Typed vs ∧ ws = vs.flatMap Plan.cells ∧ ws.length ≤ 65536 := by
  constructor
  · intro ok
    unfold readWords at ok
    split at ok <;> try contradiction
    rename_i n rest
    split at ok <;> try contradiction
    rename_i h
    obtain ⟨tail, more, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨all, rfl⟩ := tail_sound more
    exact ⟨⟨_, _, rfl, h.1, h.2.1, all⟩, rfl, by simp only [List.length_cons]; omega⟩
  · rintro ⟨⟨n, tail, rfl, pos, bound, all⟩, rfl, cap⟩
    rw [List.flatMap_cons, List.length_append, Plan.cells_length] at cap
    have hit := (readTail_iff bound).mpr ⟨all, rfl⟩
    change readWords (16 :: n :: 0 :: 0 :: tail.flatMap Plan.cells) = _
    rw [readWords, ite_eq_left ⟨pos, bound, cap⟩, hit]; rfl

theorem plan_length (vs : List Plan) : (vs.flatMap Plan.cells).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.length_append, v.cells_length, ih, List.length_cons]; omega

theorem reject_short (short : ws.length % 4 ≠ 0) : readWords ws = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro vs ok
  rw [(readWords_iff.mp ok).2.1, plan_length] at short
  omega

/-- A bad body row poisons the whole stream, even with arbitrary complete
rows before it and arbitrary data after it. -/
theorem reject_row (pre post : List Nat) (aligned : pre.length % 4 = 0)
    (bad : ¬ Guards n op d a b) :
    readWords (16 :: n :: 0 :: 0 :: (pre ++ op :: d :: a :: b :: post)) = none := by
  have fail : decode n op d a b = none := by simp [decode, bad]
  have halted : readTail n (pre ++ op :: d :: a :: b :: post) = none := by
    induction pre using readTail.induct with
    | case1 => simp [readTail, fail]
    | case2 _ _ _ _ rest ih =>
      simp only [List.length_cons] at aligned
      simp [readTail, ih (by omega)]
    | case3 t ne short =>
      rcases t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
      · exact False.elim (ne rfl)
      · contradiction
      · contradiction
      · contradiction
      · exact False.elim (short _ _ _ _ _ rfl)
  simp [readWords, halted]

/-- Unpack a byte span only if all of its 64-bit cells are present. -/
def wordsOf (bs : Bytes) : Option (List Nat) :=
  if bs.length % 8 = 0 then some (unpack 8 bs (bs.length / 8)) else none

theorem wordsOf_iff : wordsOf bytes = some ws ↔ pack 8 ws = some bytes := by
  constructor
  · intro hit
    unfold wordsOf at hit
    split at hit <;> try contradiction
    cases hit
    exact pack_unpack (by decide) (by omega)
  · intro hit
    have len := pack_length hit
    rw [wordsOf, ite_eq_left (by omega), show bytes.length / 8 = ws.length by omega,
      unpack_pack hit]

/-- The byte boundary used by `scripts/native-build.py` (not instruction
payload bytes, whose width is four). -/
def readBytes (bs : Bytes) : Option (List Plan) := (wordsOf bs).bind readWords

theorem readBytes_iff : readBytes bytes = some vs ↔
    Typed vs ∧ pack 8 (vs.flatMap Plan.cells) = some bytes ∧ vs.length ≤ 16384 := by
  rw [readBytes, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ws, load, hit⟩
    obtain ⟨ok, rfl, size⟩ := readWords_iff.mp hit
    rw [plan_length] at size
    exact ⟨ok, wordsOf_iff.mp load, by omega⟩
  · rintro ⟨ok, packed, size⟩
    exact ⟨_, wordsOf_iff.mpr packed, readWords_iff.mpr ⟨ok, rfl, by rw [plan_length]; omega⟩⟩

theorem reject_short_bytes (short : bytes.length % 32 ≠ 0) : readBytes bytes = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro vs ok
  have len := pack_length (readBytes_iff.mp ok).2.1
  rw [plan_length] at len
  omega

end FormLang.Simd.Relocation.VectorPlan
