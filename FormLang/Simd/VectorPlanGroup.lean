import FormLang.Simd.VectorPlanStream
import FormLang.Stage2.NativePassProof

/-!
# Inverting reservation expansion on raw vector and scalar input

`bootstrap/simd.form` consumes a plan record exactly when the next scalar
record has tag 5. Widths count *scalar fences*, not compact rows, and each
fence has three zero fields. Adjacent reservations need no delimiter.

`admit` checks the two input streams, not native words, table entries or
branch destinations. We factor the checks by stream since they are read-only
and only the final success is observable. In particular we reject the raw
encoding of a negative zero jump here: it would reach `back` with `k = i`
and cannot be published. `compact` handles the other destination checks.
-/
namespace FormLang.Simd.Relocation.VectorPlan
open Stage2

variable {n fuel : Nat} {ins : Isa.Instr} {xs ys : List Isa.Instr} {v : Plan}
  {vs : List Plan} {p : List Row} {ws image : List Nat}

/-- The vector projection, in reservation order. -/
def plans : List Row → List Plan
  | [] => []
  | .scalar _ :: p => plans p
  | .vector v :: p => v :: plans p

def cells (p : List Row) : List Nat := (plans p).flatMap Plan.cells

theorem mem_plans : v ∈ plans p ↔ Row.vector v ∈ p := by
  induction p with
  | nil => simp [plans]
  | cons r p ih => cases r <;> simp [plans, ih]

theorem plans_length (p : List Row) : (plans p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons r p ih => cases r <;> simp only [plans, List.length_cons] <;> omega

theorem Valid.typed (h : Valid p) : Typed (plans p) := by
  obtain ⟨n, tail, rfl, pos, bound, _, body⟩ := h
  exact ⟨n, plans tail, rfl, pos, bound, fun v hv => body _ (mem_plans.mp hv)⟩

/-- The scalar operand guards on *canonical* records. The literal bound
expresses that the raw input cell is a host u64. Fences are permitted in
the input stream but not as unconsumed scalar rows. -/
def operands : Isa.Instr → Bool
  | .basic (.li d x) => decide (d ≤ 26 ∧ x < 2^64)
  | .basic (.add d a b) | .basic (.sub d a b) => decide (d ≤ 26 ∧ a ≤ 26 ∧ b ≤ 26)
  | .basic (.ld d a) | .basic (.st d a) => decide (d ≤ 26 ∧ a ≤ 26)
  | .basic .fence => true
  | .basic (.ldw ..) | .basic (.stw ..) => false
  | .bz r o => decide (r ≤ 26 ∧ 0 ≤ o ∧ o ≤ 16384)
  | .jmp o => decide (o.natAbs ≤ 16384)

theorem operands_basic (b : Isa.Basic) : operands (.basic b) = true ↔
    NativePass.Admitted (.basic b) := by
  cases b <;> simp [operands, NativePass.Admitted, NativeCompiler.Supported]

theorem operands_bz (r : Nat) (o : Int) : operands (.bz r o) = true ↔
    r ≤ 26 ∧ 0 ≤ o ∧ o ≤ 16384 := decide_eq_true_iff

theorem operands_jmp (o : Int) : operands (.jmp o) = true ↔
    o.natAbs ≤ 16384 := decide_eq_true_iff

/-- `Isa.decode1` alone ignores unused fields, accepts out-of-range signs
and normalizes negative zero. Re-encoding checks the entire raw stream. -/
def readImage (ws : List Nat) : Option (List Isa.Instr) := do
  let xs ← Isa.decodeAll ws
  if Isa.assemble xs = ws ∧ xs.all operands then some xs else none

theorem readImage_iff : readImage ws = some xs ↔
    ws = Isa.assemble xs ∧ ∀ ins ∈ xs, operands ins = true := by
  constructor
  · intro ok
    obtain ⟨ys, _, hit⟩ := Option.bind_eq_some_iff.mp ok
    split at hit <;> try contradiction
    rename_i h
    cases hit
    exact ⟨h.1.symm, List.all_eq_true.mp h.2⟩
  · rintro ⟨rfl, all⟩
    simpa [readImage, Isa.decode_assemble] using all

private def isFence : Isa.Instr → Bool
  | .basic .fence => true
  | _ => false

private theorem isFence_iff : isFence ins = true ↔ ins = .basic .fence := by
  cases ins with
  | basic b => cases b <;> simp [isFence]
  | bz | jmp => simp [isFence]

/-- `validate` consumes exactly `width` whole records and cannot skip a
scalar or run off the end, even at the last slot of a transfer. -/
def fences : Nat → List Isa.Instr → Option (List Isa.Instr)
  | 0, xs => some xs
  | n+1, x :: xs => if isFence x then fences n xs else none
  | _, [] => none

theorem fences_iff : fences n xs = some ys ↔
    xs = List.replicate n (.basic .fence) ++ ys := by
  induction n generalizing xs with
  | zero => simp [fences]
  | succ n ih =>
    cases xs with
    | nil => simp [fences, List.replicate_succ]
    | cons x xs =>
      rw [fences, List.replicate_succ, List.cons_append, List.cons.injEq]
      split
      · rename_i h; simp [ih, isFence_iff.mp h]
      · rename_i h; simp [mt isFence_iff.mpr h]

/-- At each record consume one scalar or one vector and its reservation.
The scalar instruction count is always enough fuel, including adjacent
vectors. Neither stream may be left over when the other is exhausted. -/
def group : Nat → List Plan → List Isa.Instr → Option (List Row)
  | _, vs, [] => if vs.isEmpty then some [] else none
  | 0, _, _ :: _ => none
  | k+1, vs, x :: xs =>
    if isFence x then
      match vs with
      | [] => none
      | v :: tail => (fences v.width (x :: xs)).bind fun after =>
          (group k tail after).map (.vector v :: ·)
    else (group k vs xs).map (.scalar x :: ·)

private theorem group_sound (hit : group fuel vs xs = some p) :
    vs = plans p ∧ xs = reserve p ∧ Row.scalar (.basic .fence) ∉ p ∧ p.length ≤ fuel := by
  induction fuel generalizing vs xs p with
  | zero =>
    cases xs <;> cases vs <;> cases hit
    exact ⟨rfl, rfl, by simp, Nat.le_refl _⟩
  | succ k ih =>
    cases xs with
    | nil =>
      cases vs <;> cases hit
      exact ⟨rfl, rfl, by simp, Nat.zero_le _⟩
    | cons x xs =>
      rw [group.eq_def] at hit
      dsimp only at hit
      split at hit
      · cases vs with
        | nil => contradiction
        | cons v tail =>
          obtain ⟨after, consumed, more⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨rows, step, rfl⟩ := Option.map_eq_some_iff.mp more
          obtain ⟨rfl, rfl, clean, size⟩ := ih step
          exact ⟨rfl, fences_iff.mp consumed, by simp [clean], Nat.succ_le_succ size⟩
      · rename_i notFence
        obtain ⟨rows, step, rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨rfl, rfl, clean, size⟩ := ih step
        have ne := Ne.symm (mt isFence_iff.mpr notFence)
        exact ⟨rfl, rfl, by simp [ne, clean], Nat.succ_le_succ size⟩

private theorem group_reserve (clean : Row.scalar (.basic .fence) ∉ p) (size : p.length ≤ fuel) :
    group fuel (plans p) (reserve p) = some p := by
  induction p generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons r p ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      have tail := ih (fun mem => clean (List.mem_cons_of_mem _ mem)) (Nat.le_of_succ_le_succ size)
      cases r with
      | scalar ins =>
        have ne : isFence ins ≠ true := fun h => clean (List.mem_cons.mpr (.inl (by
          rw [isFence_iff.mp h])))
        change group (k+1) (plans p) (ins :: reserve p) = _
        rw [group.eq_def]
        dsimp only
        rw [ite_eq_right ne, tail]; rfl
      | vector v =>
        have consume := (fences_iff (xs := reserve (.vector v :: p))
          (n := v.width) (ys := reserve p)).mpr rfl
        obtain ⟨j, width⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt v.width_pos)
        have first : reserve (.vector v :: p) = .basic .fence ::
            (List.replicate j (.basic .fence) ++ reserve p) := by
          change List.replicate v.width _ ++ reserve p = _
          rw [width, List.replicate_succ, List.cons_append]
        rw [first] at consume ⊢
        rw [plans, group, ite_eq_left (by rfl)]
        simp [consume, tail]

theorem group_iff : group xs.length vs xs = some p ↔
    vs = plans p ∧ xs = reserve p ∧ Row.scalar (.basic .fence) ∉ p := by
  constructor
  · intro ok
    obtain ⟨a, b, c, _⟩ := group_sound ok
    exact ⟨a, b, c⟩
  · rintro ⟨rfl, rfl, clean⟩
    exact group_reserve clean (reserve_length p)

theorem Valid.length (h : Valid p) : 1 < p.length := by
  obtain ⟨n, tail, rfl, _, _, ne, _⟩ := h
  cases tail <;> first | contradiction | simp

private theorem Valid.first (h : Valid p) : (reserve p).head?.any isFence = true := by
  obtain ⟨n, tail, rfl, _⟩ := h
  change (List.replicate (10 + n) _ ++ reserve tail).head?.any isFence = true
  rw [Nat.add_comm, List.replicate_succ]; rfl

private theorem valid_of_group (ok : Typed (plans p)) (clean : Row.scalar (.basic .fence) ∉ p)
    (start : (reserve p).head?.any isFence = true) (size : 1 < p.length) : Valid p := by
  obtain ⟨n, vs, eq, pos, bound, all⟩ := ok
  cases p with
  | nil => contradiction
  | cons head tail =>
    cases head with
    | scalar ins =>
      have fence := (isFence_iff (ins := ins)).mp start
      exact False.elim (clean (by simp [fence]))
    | vector v =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      refine ⟨n, tail, rfl, pos, bound, ?_, ?_⟩
      · rintro rfl; contradiction
      · rintro (ins | w) mem
        · rintro rfl
          exact clean (List.mem_cons_of_mem _ mem)
        · exact all w (mem_plans.mpr mem)

/-- A single bound on the reserved ISA suffices for both input streams.
The compact size also meets the host's positive, whole-row size checks. -/
theorem Valid.capacities (ok : Valid p) (space : (Isa.assemble (reserve p)).length ≤ 65536) :
    4 ≤ (cells p).length ∧ (cells p).length ≤ 65536 ∧
    8 ≤ 4 * p.length ∧ 4 * p.length ≤ (Isa.assemble (reserve p)).length ∧
    (reserve p).length ≤ 16384 ∧ offset p p.length + 1 ≤ 241664 := by
  obtain ⟨fit, rows, payload⟩ := Relocation.capacities space
  have nonempty := ok.length
  have count := plans_length p
  have positive : 0 < (plans p).length := by
    obtain ⟨_, _, eq, _⟩ := ok.typed
    rw [eq, List.length_cons]; omega
  rw [cells, plan_length]
  omega

/-- Plan and scalar ISA admission. The two input list lengths are the
counts supplied in header cells 0 and 1, in units of 64-bit words. -/
def admit (ws image : List Nat) : Option (List Row) := do
  let vs ← readWords ws
  let xs ← readImage image
  if 4 ≤ image.length ∧ image.length ≤ 65536 ∧ xs.head?.any isFence then
    let p ← group xs.length vs xs
    if 1 < p.length then some p else none
  else none

/-- Exact mixed admission. Neither stream is assumed to come from an
assembler. In particular a fence in the purported scalar body must be
claimed in full by the next plan record; no trailing plan is permitted. -/
theorem admit_iff : admit ws image = some p ↔
    Valid p ∧ (∀ ins ∈ reserve p, operands ins = true) ∧ ws = cells p ∧
    image = Isa.assemble (reserve p) ∧ image.length ≤ 65536 := by
  constructor
  · intro hit
    obtain ⟨vs, vec, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨xs, scalar, hit⟩ := Option.bind_eq_some_iff.mp hit
    split at hit <;> try contradiction
    rename_i header
    obtain ⟨rows, grouped, hit⟩ := Option.bind_eq_some_iff.mp hit
    split at hit <;> try contradiction
    rename_i size
    cases hit
    obtain ⟨rfl, rfl, clean⟩ := group_iff.mp grouped
    obtain ⟨typed, wire, _⟩ := readWords_iff.mp vec
    obtain ⟨isa, fields⟩ := readImage_iff.mp scalar
    exact ⟨valid_of_group typed clean header.2.2 size, fields, wire, isa, header.2.1⟩
  · rintro ⟨ok, fields, rfl, rfl, space⟩
    obtain ⟨_, cap, lo, fit, _⟩ := ok.capacities space
    have plan := readWords_iff.mpr ⟨ok.typed, rfl, cap⟩
    have scalar := readImage_iff.mpr ⟨rfl, fields⟩
    have merge := group_iff.mpr ⟨rfl, rfl, ok.no_fence⟩
    have floor : 4 ≤ (Isa.assemble (reserve p)).length := by omega
    simp only [admit, cells, bind, plan, scalar, Option.bind_some,
      floor, space, ok.first, true_and, ↓reduceIte, merge, ok.length]

theorem reject_iff : admit ws image = none ↔ ¬ ∃ p, Valid p ∧
    (∀ ins ∈ reserve p, operands ins = true) ∧ ws = cells p ∧
    image = Isa.assemble (reserve p) ∧ image.length ≤ 65536 := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, admit_iff, not_exists]

theorem reject_truncated (short : ws.length % 4 ≠ 0 ∨ image.length % 4 ≠ 0) :
    admit ws image = none := by
  rw [reject_iff]
  rintro ⟨p, _, _, rfl, rfl, _⟩
  rw [cells, plan_length, Isa.assemble_length] at short
  omega

def admitBytes (plan isa : Artifact.Bytes) : Option (List Row) := do
  admit (← wordsOf plan) (← wordsOf isa)

theorem admitBytes_iff {plan isa : Artifact.Bytes} : admitBytes plan isa = some p ↔
    Valid p ∧ (∀ ins ∈ reserve p, operands ins = true) ∧
    HostPacking.pack 8 (cells p) = some plan ∧
    HostPacking.pack 8 (Isa.assemble (reserve p)) = some isa ∧
    (Isa.assemble (reserve p)).length ≤ 65536 := by
  simp only [admitBytes, bind, Option.bind_eq_some_iff, wordsOf_iff, admit_iff]
  constructor
  · rintro ⟨_, load, _, wire, ok, fields, rfl, rfl, cap⟩
    exact ⟨ok, fields, load, wire, cap⟩
  · rintro ⟨ok, fields, load, wire, cap⟩
    exact ⟨_, load, _, wire, ok, fields, rfl, rfl, cap⟩

end FormLang.Simd.Relocation.VectorPlan
