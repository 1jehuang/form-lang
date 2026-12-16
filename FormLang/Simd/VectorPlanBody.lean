import FormLang.Simd.VectorPlanGroup
import FormLang.Simd.RelocationPayload

/-!
# SIMD native input checks and in-place publication

The native side of `bootstrap/simd.form` receives *absolute* table entries
and 32-bit instructions widened to host cells. We use the existing
`SysReloc.Table` memory view. `patchRow` reads the two boundary entries
and, for a vector, every interior entry as well. The next `record` load is
the preceding row's final boundary. Together with the two endpoints this
checks all cursors. A descending pair has zero natural difference and is
rejected (a wrapped u64 difference from an in-range cursor exceeds 8).

Importantly a literal's width comes from those input entries, not from
re-lowering its immediate. For a scalar backend result we prove that all
these checks pass and recover `Relocation.patched` exactly. This is not a
claim that arbitrary guest-accepted payloads are correct scalar code.
-/
namespace FormLang.Simd.Relocation.VectorPlan
open Stage2 Backend.Rv64

variable {p : List Row} {i k : Nat} {r : Row} {ins : Isa.Instr} {v : Plan}
  {raw : List Nat} {s : Isa.MSt}

private instance (ins : Isa.Instr) (w : Nat) : Decidable (WidthOK ins w) := by
  unfold WidthOK
  cases ins with
  | basic x => cases x <;> infer_instance
  | bz | jmp => infer_instance

private def scalarWords (raw : List Nat) (base width : Nat) : Bool :=
  (List.range width).all fun k => raw[base + k]?.any (· != 301990003)

private def validate (raw : List Nat) (s : Isa.MSt) (pc base width : Nat) : Bool :=
  (List.range width).all fun k =>
    s.mem (s.regs 11 + (pc + k)) == 5248000 + base + k && raw[base + k]? == some 301990003

/-- Raw scalar width, span, table and sentinel checks for one grouped
row. No `rvLen`, semantic lowering or encoded payload oracle is consulted. -/
def patchRow (p : List Row) (raw : List Nat) (s : Isa.MSt) (i : Nat) (r : Row) : Option (List Nat) :=
  let lo := s.mem (s.regs 11 + oldPC p i)
  let hi := s.mem (s.regs 11 + oldPC p (i+1))
  let base := lo - 5248000
  let width := hi - lo
  if 5248000 ≤ lo ∧ hi ≤ 5248000 + (raw.length - 1) then
    match r with
    | .scalar ins =>
      if WidthOK ins width ∧ scalarWords raw base width then some ((raw.drop base).take width)
      else none
    | .vector v =>
      if width = v.width ∧ validate raw s (oldPC p i) base v.width then some v.patch else none
  else none

/-- Native count, first and last instructions, initial and terminal
relocation loads. The other two counts are checked by `admit`. -/
abbrev Header (p : List Row) (raw : List Nat) (s : Isa.MSt) : Prop :=
  2 ≤ raw.length ∧ raw.length ≤ 241664 ∧ raw[0]? = some 301990003 ∧
  raw[raw.length - 1]? = some 115 ∧ s.mem (s.regs 11) = 5248000 ∧
  s.mem (s.regs 11 + (reserve p).length) = 5248000 + (raw.length - 1)

/-- `copy` checks the whole result *after* patching and retains ECALL. -/
def checkBody (p : List Row) (raw : List Nat) (s : Isa.MSt) : Option (List Nat) :=
  if Header p raw s then do
    let chunks ← (p.mapIdx (patchRow p raw s)).mapM id
    let out := chunks.flatten ++ [115]
    if out.all (· < 2^32) then some out else none
  else none

private theorem offset_le (p : List Row) (i : Nat) : offset p i ≤ offset p p.length := by
  rw [offset, offset, List.take_length]
  refine Nat.le.intro (k := ((p.drop i).map Row.words).sum) ?_
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem scalar_slice (src : p[i]? = some (.scalar ins)) (raw : List Nat) :
    ((patched p raw).drop (offset p i)).take (rvLen ins) =
      (raw.drop (offset p i)).take (rvLen ins) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < rvLen ins
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop,
      List.getElem?_drop, patched_scalar raw src hk]
  · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]

private theorem vector_slice (payload : ScalarPayload p raw) (src : p[i]? = some (.vector v)) :
    ((patched p raw).drop (offset p i)).take v.width = v.patch := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < v.width
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, (payload.vector src hk).2]
  · rw [List.getElem?_take_eq_none (by omega), List.getElem?_eq_none (by rw [v.patch_length]; omega)]

private theorem scalar_checks (payload : ScalarPayload p raw)
    (tab : SysReloc.Table (reserve p) NativePass.payload s) (ok : Valid p)
    (src : p[i]? = some (.scalar ins)) :
    WidthOK ins (rvLen ins) ∧ scalarWords raw (offset p i) (rvLen ins) = true := by
  have noFence : ins ≠ .basic .fence := by
    rintro rfl
    exact ok.no_fence (List.mem_iff_getElem?.mpr ⟨_, src⟩)
  have checks := payload.scalar tab src noFence
  rw [table_scalar tab src] at checks
  refine ⟨checks.1, List.all_eq_true.mpr ?_⟩
  intro k mem
  obtain ⟨w, hit, ne⟩ := checks.2 k (List.mem_range.mp mem)
  simp [hit, ne]

private theorem vector_checks (payload : ScalarPayload p raw)
    (tab : SysReloc.Table (reserve p) NativePass.payload s) (src : p[i]? = some (.vector v)) :
    validate raw s (oldPC p i) (offset p i) v.width = true := by
  apply List.all_eq_true.mpr
  intro k mem
  have hk := List.mem_range.mp mem
  simp [table_fence tab src hk, (payload.vector src hk).1]

/-- Every raw row passes its own guards and contributes exactly its slice
of the scalar backend's in-place patch stream. -/
theorem patchRow_exact (payload : ScalarPayload p raw)
    (tab : SysReloc.Table (reserve p) NativePass.payload s) (ok : Valid p)
    (src : p[i]? = some r) :
    patchRow p raw s i r = some (((patched p raw).drop (offset p i)).take r.words) := by
  have hi := (List.getElem?_eq_some_iff.mp src).choose
  have span : 5248000 + offset p (i+1) ≤ 5248000 + (raw.length - 1) := by
    rw [payload.size.1, Nat.add_sub_cancel]
    exact Nat.add_le_add_left (offset_le p _) _
  have lo : 5248000 ≤ 5248000 + offset p i := Nat.le_add_right _ _
  have width : 5248000 + offset p (i+1) - (5248000 + offset p i) = r.words := by
    rw [offset_succ src]; omega
  simp only [patchRow, table_entry tab hi, table_entry tab (Nat.le_of_lt hi), lo, span,
    and_self, ↓reduceIte, width, Nat.add_sub_cancel_left]
  cases r with
  | scalar ins =>
    dsimp only
    split
    · exact congrArg some (scalar_slice src raw).symm
    · rename_i bad
      exact False.elim (bad (scalar_checks payload tab ok src))
  | vector v =>
    simp only [Row.words, v.patch_length, vector_checks payload tab src, vector_slice payload src,
      and_self, ↓reduceIte]

private def slices (p : List Row) (words : List Nat) :=
  p.mapIdx fun i r => (words.drop (offset p i)).take r.words

private theorem slices_flatten (p : List Row) (words : List Nat) :
    (slices p words).flatten = words.take (p.map Row.words).sum := by
  induction p generalizing words with
  | nil => rfl
  | cons r p ih =>
    have next (i : Nat) : offset (r :: p) (i+1) = r.words + offset p i := by
      simp [offset]
    rw [slices, List.mapIdx_cons, List.flatten_cons, List.map_cons, List.sum_cons, List.take_add]
    have zero : offset (r :: p) 0 = 0 := rfl
    simp only [zero, List.drop_zero, next, ← List.drop_drop]
    rw [← ih]; rfl

private theorem patchRows_exact (payload : ScalarPayload p raw)
    (tab : SysReloc.Table (reserve p) NativePass.payload s) (ok : Valid p) :
    (p.mapIdx (patchRow p raw s)).mapM id = some (slices p (patched p raw)) := by
  have eq : p.mapIdx (patchRow p raw s) = (slices p (patched p raw)).map some := by
    rw [List.mapIdx_eq_iff]
    intro i
    rw [slices, List.getElem?_map, List.getElem?_mapIdx]
    cases src : p[i]? with
    | none => rfl
    | some r => simp [patchRow_exact payload tab ok src]
  rw [eq]
  generalize slices p (patched p raw) = chunks
  induction chunks with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.mapM_cons, ih]; rfl

private theorem slices_terminal (payload : ScalarPayload p raw) :
    (slices p (patched p raw)).flatten ++ [115] = patched p raw := by
  have len : (patched p raw).length = offset p p.length + 1 := payload.size.2.trans payload.size.1
  have total : (p.map Row.words).sum = offset p p.length := by rw [offset, List.take_length]
  have eq := List.take_add_one (l := patched p raw) (i := offset p p.length)
  rw [payload.terminal.2, ← len, List.take_length] at eq
  rw [slices_flatten, total]
  exact eq.symm

theorem header_of_scalar (payload : ScalarPayload p raw)
    (tab : SysReloc.Table (reserve p) NativePass.payload s) (ok : Valid p)
    (space : (Isa.assemble (reserve p)).length ≤ 65536) : Header p raw s := by
  have cap := (ok.capacities space).2.2.2.2.2
  have first : raw[0]? = some 301990003 := by
    obtain ⟨n, tail, rfl, _⟩ := ok
    exact (payload.vector (i := 0) (v := .init n) rfl (Plan.width_pos _)).1
  have len := payload.size.1
  have last := payload.terminal.1
  have start := table_entry tab (i := 0) (Nat.zero_le _)
  have stop := table_entry tab (Nat.le_refl p.length)
  rw [oldPC_terminal] at stop
  have pos : 2 ≤ raw.length := by
    apply Nat.le_of_not_gt
    intro bad
    rw [show offset p p.length = 0 by omega, first] at last
    contradiction
  exact ⟨pos, by omega, first, by rw [len, Nat.add_sub_cancel, last], start,
    by rw [len, Nat.add_sub_cancel, stop]⟩

/-- Raw payload and relocation checks need no separate width, sentinel,
copy-bound or header-success assumptions on a scalar backend result. -/
theorem checkBody_exact (payload : ScalarPayload p raw)
    (tab : SysReloc.Table (reserve p) NativePass.payload s) (ok : Valid p)
    (space : (Isa.assemble (reserve p)).length ≤ 65536) :
    checkBody p raw s = some (patched p raw) := by
  have small : (patched p raw).all (· < 2^32) = true := by
    simpa [List.all_eq_true] using payload.bound ok.init_bound
  simp only [checkBody, ite_eq_left (header_of_scalar payload tab ok space),
    patchRows_exact payload tab ok, bind, Option.bind_some, slices_terminal payload, small, ↓reduceIte]

end FormLang.Simd.Relocation.VectorPlan
