import FormLang.Simd.VectorPlanFrame
import FormLang.Stage2.NamedScalar

/-!
# When does the scalar emitter deliver a reserved payload?

Valid compact targets are not by themselves sufficient for a raw mixed
program. A long forward conditional can exceed the scalar RV64 branch
range even though its destination is legal. Direct jumps, in contrast,
always fit at the SIMD image limit. `payload_iff` isolates exactly this
remaining obligation, and `reach_short` discharges it for short gates.
-/
namespace FormLang.Simd.Relocation.VectorPlan
open Backend.Rv64 Stage2

variable {p : List Row} {ws isa raw : List Nat} {i k : Nat} {ins : Isa.Instr}

/-- Signed byte displacement, measured after *all* scalar expansions. -/
def Reach (p : List Row) : Prop :=
  ∀ i r d, p[i]? = some (.scalar (.bz r d)) → ∀ j, j ≤ p.length →
    (oldPC p i : Int) + d = oldPC p j → fits (4 * ((offset p j : Int) - offset p i)) 13 = true

/-- In particular the named language's +2 gates fit, with no need to
inspect the skipped row. The generic bound uses at most 8 words per slot. -/
theorem reach_short (short : ∀ (i r : Nat) (d : Int),
    p[i]? = some (.scalar (.bz r d)) → 0 ≤ d ∧ d ≤ 127) :
    Reach p := by
  intro i r d src j _ target
  obtain ⟨pos, bound⟩ := short _ _ _ src
  have eq : oldPC p j = oldPC p i + d.toNat := by omega
  have diff (xs : List Isa.Instr) (i n : Nat) :
      start xs (i+n) = start xs i + start (xs.drop i) n := by
    rw [start, List.take_add, List.map_append, List.sum_append]; rfl
  rw [← start_reserve, ← start_reserve, eq, diff]
  have := SysReloc.capacity ((reserve p).drop (oldPC p i)) d.toNat
  simp [fits]; omega

private theorem unreserve (src : (reserve p)[k]? = some ins) (ne : ins ≠ .basic .fence) :
    ∃ i, p[i]? = some (.scalar ins) ∧ oldPC p i = k := by
  induction p generalizing k with
  | nil => contradiction
  | cons r p ih =>
    change (r.old ++ reserve p)[k]? = some ins at src
    by_cases hk : k < r.old.length
    · rw [List.getElem?_append_left hk] at src
      cases r with
      | scalar x =>
        have : k = 0 := by simp [Row.old] at hk; omega
        subst k
        cases src
        exact ⟨0, rfl, rfl⟩
      | vector v =>
        rw [Row.old, List.getElem?_replicate_of_lt (by simpa [Row.old] using hk)] at src
        exact False.elim (ne (Option.some.inj src.symm))
    rw [List.getElem?_append_right (by omega)] at src
    obtain ⟨i, hit, eq⟩ := ih src
    refine ⟨i+1, hit, ?_⟩
    have step : oldPC (r :: p) (i+1) = r.old.length + oldPC p i := by simp [oldPC, reserve]
    rw [step, eq]; omega

private theorem ordinary (fields : ∀ ins ∈ reserve p, operands ins = true) :
    usesZeroTemp (reserve p) = false := by
  apply NativeBootstrap.ordinary
  intro ins mem
  cases ins with
  | basic b => exact (operands_basic _).mp (fields _ mem)
  | bz | jmp => trivial

private theorem jump_fits (size : (reserve p).length ≤ 16384) (i j : Nat) :
    fits (4 * ((offset p j : Int) - offset p i)) 21 = true := by
  rw [← start_reserve, ← start_reserve]
  have := SysReloc.capacity (reserve p) (oldPC p i)
  have := SysReloc.capacity (reserve p) (oldPC p j)
  simp [fits]; omega

private theorem lower_one (fields : ∀ ins ∈ reserve p, operands ins = true)
    (size : (reserve p).length ≤ 16384) (edges : Edges p) (reach : Reach p)
    (src : (reserve p)[k]? = some ins) : ∃ xs, lowerI (reserve p) k ins = .ok xs := by
  have good := fields ins (List.mem_iff_getElem?.mpr ⟨_, src⟩)
  cases ins with
  | basic b =>
    obtain ⟨xs, hit, _⟩ := NamedScalar.chunk ((operands_basic _).mp good)
    exact ⟨xs, hit⟩
  | bz r d =>
    obtain ⟨i, row, rfl⟩ := unreserve src (by simp)
    obtain ⟨j, _, bound, eq⟩ := edges _ _ row
    have regOK := ((operands_bz _ _).mp good).1
    have fit := reach _ _ _ row _ bound eq
    refine ⟨[.beq (5+r) 0 ((offset p j : Int) - offset p i)], ?_⟩
    simp [lowerI, lowerUsing, scalar_target bound eq, fit, reg, regOK,
      bind, Except.bind, pure, Except.pure]
  | jmp d =>
    obtain ⟨i, row, rfl⟩ := unreserve src (by simp)
    obtain ⟨j, _, bound, eq⟩ := edges _ _ row
    refine ⟨[.j ((offset p j : Int) - offset p i)], ?_⟩
    simp [lowerI, lowerUsing, scalar_target bound eq, jump_fits size i j,
      bind, Except.bind, pure, Except.pure]

private theorem lower_rows (code tail : List Isa.Instr) (k : Nat)
    (each : ∀ j ins, tail[j]? = some ins → ∃ chunk, lowerI code (k+j) ins = .ok chunk) :
    ∃ xs, lowerFrom code k tail = .ok xs := by
  induction tail generalizing k with
  | nil => exact ⟨[.ecall], rfl⟩
  | cons ins tail ih =>
    obtain ⟨chunk, first⟩ := each 0 ins rfl
    obtain ⟨more, rest⟩ := ih (k+1) (by
      intro j x hit
      rw [show k+1+j = k+(j+1) by omega]
      exact each (j+1) x hit)
    rw [Nat.add_zero] at first
    exact ⟨chunk ++ more, by simp [lowerFrom, first, rest, bind, Except.bind, pure, Except.pure]⟩

private theorem reach_of_payload (payload : ScalarPayload p raw) : Reach p := by
  intro i r d src j bound eq
  obtain ⟨code, lowered, _⟩ := payload.lowered
  obtain ⟨lt, instr⟩ := List.getElem?_eq_some_iff.mp (reserve_scalar src)
  obtain ⟨chunk, _, _, emit, _⟩ := (lowerFrom_layout _ _ _ _ lowered).1 _ lt
  rw [Nat.zero_add, instr, lowerI, lowerUsing, scalar_target bound eq] at emit
  cases fit : fits (4 * ((offset p j : Int) - offset p i)) 13 with
  | true => rfl
  | false => simp [fit, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at emit

/-- No assumption that the reserved scalar instruction stream lowers or
that the zero-temporary special path was avoided. -/
theorem payload_iff (hit : admit ws isa = some p) (edges : Edges p) :
    (∃ raw, ScalarPayload p raw) ↔ Reach p := by
  refine ⟨fun ⟨_, payload⟩ => reach_of_payload payload, ?_⟩
  intro reach
  obtain ⟨_, fields, _, rfl, cap⟩ := admit_iff.mp hit
  have size := (Relocation.capacities cap).2.1
  obtain ⟨xs, lowered⟩ := lower_rows (reserve p) (reserve p) 0 (by
    intro j ins src
    rw [Nat.zero_add]
    exact lower_one fields size edges reach src)
  have normal := ordinary fields
  refine ⟨xs.map RInstr.encode, normal, ?_⟩
  rw [Reloc.words_eq, lower, lowerProgram, ite_eq_right (by simp [normal]), lowerA, lowered]; rfl

/-- The complete two-pass compiler plus the stage-37 checks accept iff
all destinations are legal and all expanded conditionals are in range. -/
theorem emission_iff (hit : admit ws isa = some p) :
    (∃ raw out, Reloc.words (reserve p) = .ok raw ∧
      runWords (frame ws isa raw (nativeTable p)) = some out) ↔ Edges p ∧ Reach p := by
  obtain ⟨ok, fields, rfl, rfl, cap⟩ := admit_iff.mp hit
  constructor
  · rintro ⟨raw, out, emitted, done⟩
    have payload : ScalarPayload p raw := ⟨ordinary fields, emitted⟩
    rw [runWords_exact ok fields cap payload] at done
    obtain ⟨rows, compacted, _⟩ := Option.map_eq_some_iff.mp done
    exact ⟨(compact_iff_edges hit).mp (Option.isSome_iff_exists.mpr ⟨_, compacted⟩),
      reach_of_payload payload⟩
  · rintro ⟨edges, reach⟩
    obtain ⟨raw, payload⟩ := (payload_iff hit edges).mpr reach
    obtain ⟨rows, packed⟩ := Option.isSome_iff_exists.mp ((compact_iff_edges hit).mpr edges)
    exact ⟨raw, (rows, patched p raw), payload.emitted,
      by rw [runWords_exact ok fields cap payload, packed]; rfl⟩

end FormLang.Simd.Relocation.VectorPlan
