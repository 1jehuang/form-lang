import FormLang.Simd.VectorPlanReach
import FormLang.Simd.Relocation

/-!
# Packed vector-plan admission through SIMD publication

* `readWords_iff` and `readBytes_iff` characterize the plan alone.
* `admit_iff`, `admitBytes_iff` invert both projections of a mixed stream.
  `accepted_iff` adds exact control destinations in the reserved program.
* `runWords_iff` and `runBytes_iff` characterize the whole stage input,
  including untrusted native payload and relocation table.
* `emission_iff` adds actual scalar lowering. `emit` constructs the input
  frame, both published byte sequences and the two output counts from a
  legal mixed program, with no assumed successful pass or payload.

These are algorithm-level claims. Source assembly, executing the guest,
physical memory and transfer of the snapshots are separate questions.
-/
namespace FormLang.Simd.Relocation.VectorPlan
open Stage2 Backend.Rv64

variable {p : List Row} {raw : List Nat} {image : List (List Nat)}

private theorem vector_bound (ok : Valid p) {v : Plan} (src : Row.vector v ∈ p)
    (w : Nat) (mem : w ∈ v.cells) : w < 2^64 := by
  cases v with
  | init n =>
    have := ok.init_bound n src
    simp [Plan.cells] at mem; omega
  | bin f d a b =>
    have tag : ∃ op, (Plan.bin f d a b).cells = [op,d.val,a.val,b.val] ∧ op ≤ 29 := by
      cases f <;> exact ⟨_, rfl, by decide⟩
    obtain ⟨op, fields, bound⟩ := tag
    simp [fields] at mem; omega
  | mov | complement | splat | load | store => simp [Plan.cells] at mem; omega

private theorem scalar_bound {ins : Isa.Instr} (good : operands ins = true)
    (w : Nat) (mem : w ∈ Isa.encode ins) : w < 2^64 := by
  cases ins with
  | basic b => cases b <;> simp [operands, Isa.encode] at good mem <;> omega
  | bz | jmp =>
    simp [operands] at good
    simp [Isa.encode, Isa.encInt] at mem
    split at mem <;> simp at mem <;> omega

/-- Plan bytes, without an extra count or padding. -/
theorem pack_cells (ok : Valid p) : HostPacking.pack 8 (cells p) =
    some ((cells p).flatMap (le · 8)) := by
  refine HostPacking.pack_exact.mpr ⟨by decide, ?_, rfl⟩
  intro w mem
  obtain ⟨v, src, slot⟩ := List.mem_flatMap.mp mem
  exact vector_bound ok (mem_plans.mp src) w slot

theorem pack_isa (fields : ∀ ins ∈ reserve p, operands ins = true) :
    HostPacking.pack 8 (Isa.assemble (reserve p)) =
      some ((Isa.assemble (reserve p)).flatMap (le · 8)) := by
  refine HostPacking.pack_exact.mpr ⟨by decide, ?_, rfl⟩
  intro w mem
  obtain ⟨ins, src, slot⟩ := List.mem_flatMap.mp mem
  exact scalar_bound (fields ins src) w slot

private theorem table_bound (space : (Isa.assemble (reserve p)).length ≤ 65536)
    (w : Nat) (mem : w ∈ nativeTable p) : w < 2^64 := by
  obtain ⟨k, hit⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have hk : k ≤ (reserve p).length := by simp [nativeTable, Reloc.layout] at lt; omega
  simp [nativeTable, Reloc.lookup _ _ hk] at hit
  have := SysReloc.capacity (reserve p) k
  rw [Isa.assemble_length] at space
  omega

private theorem pack_frame (ok : Valid p) (fields : ∀ ins ∈ reserve p, operands ins = true)
    (space : (Isa.assemble (reserve p)).length ≤ 65536) (payload : ScalarPayload p raw) :
    ∃ bytes, HostPacking.pack 8 (frame (cells p) (Isa.assemble (reserve p)) raw (nativeTable p)) =
      some bytes := by
  have plan := (ok.capacities space).2.1
  have size := (header_of_scalar payload (table_layout p) ok space).2.1
  refine ⟨_, HostPacking.pack_exact.mpr ⟨by decide, ?_, rfl⟩⟩
  intro w mem
  change w < 2^64
  simp only [frame, List.mem_cons, List.mem_append] at mem
  rcases mem with count | count | count | vector | scalar | word | tab
  · omega
  · omega
  · omega
  · exact (HostPacking.pack_exact.mp (pack_cells ok)).2.1 _ vector
  · exact (HostPacking.pack_exact.mp (pack_isa fields)).2.1 _ scalar
  · have := NativeWordBounds.words_bound payload.normal payload.emitted w word
    omega
  · exact table_bound space _ tab

/-- The complete little-endian input exists. Unpacking it, validating the
plan and every native span, resolving branches and patching give the same
result as the existing relocation algorithm, including its failures. -/
theorem runBytes_exact (ok : Valid p) (fields : ∀ ins ∈ reserve p, operands ins = true)
    (space : (Isa.assemble (reserve p)).length ≤ 65536) (payload : ScalarPayload p raw) :
    ∃ bytes, HostPacking.pack 8 (frame (cells p) (Isa.assemble (reserve p)) raw (nativeTable p)) =
      some bytes ∧ runBytes bytes = (compact p).map fun rows => (rows, patched p raw) := by
  obtain ⟨bytes, packed⟩ := pack_frame ok fields space payload
  exact ⟨bytes, packed, by
    rw [runBytes, wordsOf_iff.mpr packed, Option.bind_some, runWords_exact ok fields space payload]⟩

private theorem magnitude {i m q : Nat} {back : Bool} (hi : i < p.length)
    (edge : retarget p i back m = some q) : q ≤ p.length := by
  obtain ⟨j, _, bound, _, delta, _⟩ := retarget_sound edge
  unfold signed at delta
  split at delta <;> omega

private theorem compact_bound (ok : Valid p) (fields : ∀ ins ∈ reserve p, operands ins = true)
    (space : (Isa.assemble (reserve p)).length ≤ 65536) (done : compact p = some image)
    (w : Nat) (mem : w ∈ image.flatten) : w < 2^64 := by
  obtain ⟨row, inside, slot⟩ := List.mem_flatten.mp mem
  obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp inside
  have hi := (List.getElem?_eq_some_iff.mp hit).choose
  rw [(compact_size done).1] at hi
  have src := List.getElem?_eq_getElem hi
  obtain ⟨_, out, emit⟩ := compact_at done src
  rw [hit] at out
  cases out
  have size := (Relocation.capacities space).1
  cases eq : p[i] with
  | vector v =>
    rw [eq, compactRow] at emit
    cases emit
    exact vector_bound ok (List.mem_iff_getElem?.mpr ⟨_, src.trans (congrArg some eq)⟩) _ slot
  | scalar ins =>
    rw [eq] at emit src
    have good := fields _ (List.mem_iff_getElem?.mpr ⟨_, reserve_scalar src⟩)
    cases ins with
    | basic b =>
      have wire : row = Isa.encode (.basic b) := by cases b <;> cases emit <;> rfl
      exact scalar_bound good _ (wire ▸ slot)
    | bz r off =>
      simp only [compactRow] at emit
      split at emit <;> try contradiction
      obtain ⟨q, edge, rfl⟩ := Option.map_eq_some_iff.mp emit
      have := magnitude hi edge
      have := ((operands_bz _ _).mp good).1
      simp at slot; omega
    | jmp off =>
      simp only [compactRow] at emit
      obtain ⟨q, edge, rfl⟩ := Option.map_eq_some_iff.mp emit
      have := magnitude hi edge
      have sign : (Isa.encInt off).1 ≤ 1 := by unfold Isa.encInt; split <;> simp
      simp at slot; omega

/-- The actual output split. The ISA is u64, not u32, in particular for
large literals. The checked payload is u32 and ends at the original ECALL. -/
structure Emission (p : List Row) (raw : List Nat) (rows : List (List Nat))
    (input image body : Artifact.Bytes) : Prop where
  scalar : ScalarPayload p raw
  packed : HostPacking.pack 8 (frame (cells p) (Isa.assemble (reserve p)) raw (nativeTable p)) =
    some input
  compacted : compact p = some rows
  result : runBytes input = some (rows, patched p raw)
  counts : status (runBytes input) = (4 * p.length, 0, 4 * p.length + raw.length)
  isa : HostPacking.pack 8 rows.flatten = some image
  payload : HostPacking.pack32 (patched p raw) = some body
  lengths : image.length = 32 * p.length ∧ body.length = 4 * raw.length
  terminal : (patched p raw)[raw.length - 1]? = some 115

/-- From a valid mixed program alone: ordinary scalar lowering, whole raw
frame and the compact ISA plus patched words at the byte interface. The
only native displacement obligation is `Reach` for conditionals. -/
theorem emit (ok : Valid p) (fields : ∀ ins ∈ reserve p, operands ins = true)
    (space : (Isa.assemble (reserve p)).length ≤ 65536) (edges : Edges p) (reach : Reach p) :
    ∃ raw rows input image body, Emission p raw rows input image body := by
  have hit := admit_iff.mpr ⟨ok, fields, rfl, rfl, space⟩
  obtain ⟨raw, payload⟩ := (payload_iff hit edges).mpr reach
  obtain ⟨rows, done⟩ := Option.isSome_iff_exists.mp ((compact_iff_edges hit).mpr edges)
  obtain ⟨input, packed, result⟩ := runBytes_exact ok fields space payload
  rw [done, Option.map_some] at result
  have isa : HostPacking.pack 8 rows.flatten = some (rows.flatten.flatMap (le · 8)) :=
    HostPacking.pack_exact.mpr ⟨by decide, compact_bound ok fields space done, rfl⟩
  obtain ⟨_, body, _, output, _, _, _⟩ := payload.packed ok.init_bound
  refine ⟨raw, rows, input, _, body, payload, packed, done, result, ?_, isa, output, ?_, ?_⟩
  · rw [result, status, (compact_size done).2, payload.size.2]
  · rw [HostPacking.pack_length isa, HostPacking.pack_length output,
      (compact_size done).2, payload.size.2]
    omega
  · rw [payload.size.1, Nat.add_sub_cancel, payload.terminal.2]

end FormLang.Simd.Relocation.VectorPlan

/-! ## Raw stage controls

The snapshots below use 64-bit cells read back at the independent RV64
guest interface. They exercise the decoder and the two output partitions,
not just the field encoder. They are not used by the general theorems.
-/
namespace FormLang.Simd.Relocation.VectorPlan.Cases

private def reserved (n : Nat) := (List.replicate n [5,0,0,0]).flatten

private def table := (List.range 12).map (5248000 + ·)

private def addFrame (tail : List Nat) := frame ([16,1,0,0] ++ tail) (reserved 12)
  (List.replicate 12 301990003 ++ [115]) (table ++ [5248012])

/-- `registers` / `vectors a` / `a = a + a`, also matching `./form`
at ELF offset 0x5000 and its `--kind form` output. -/
theorem one_add : runWords (addFrame [22,0,0,0]) = some
    ([[16,1,0,0], [22,0,0,0]],
     [0x20000213, 0x10022073, 0xcd927257, 0xffc20213, 0x20463, 0x100073,
      0x10000b7, 0xffd08093, 0x1137, 0xffd10113, 0x5e003057, 0x2000057, 0x73]) := by decide

/-- Missing, truncated, out-of-bank, surplus and repeated setup records. -/
theorem bad_plan : runWords (addFrame []) = none ∧ runWords (addFrame [17,0,0]) = none ∧
    runWords (addFrame [22,0,0,1]) = none ∧ runWords (addFrame [17,0,0,0,17,0,0,0]) = none ∧
    runWords (addFrame [16,1,0,0]) = none := by decide

private def scalar (row words : List Nat) := runWords (frame [16,1,0,0] (reserved 11 ++ row)
  (List.replicate 11 301990003 ++ words ++ [115]) (table ++ [5248011 + words.length]))

/-- A one-row plan can have a nonempty scalar body. The stage really
accepts an eight-word *noncanonical* expansion of literal 1. Validation
is not a proof that the supplied words implement that scalar instruction. -/
theorem literal_width : status (scalar [0,0,1,0] (List.replicate 8 1)) = (8,0,28) ∧
    scalar [0,0,1,0] (List.replicate 9 1) = none ∧ scalar [0,0,1,0] [2^32] = none ∧
    scalar [0,0,1,0] [1,301990003,2] = none := by decide

/-- Same decoded instruction but only the forward self jump survives. -/
theorem negative_zero : status (scalar [7,0,0,0] [0x100293]) = (8,0,21) ∧
    status (scalar [7,1,0,0] [0x100293]) = (0,0,0) := by decide

end FormLang.Simd.Relocation.VectorPlan.Cases
