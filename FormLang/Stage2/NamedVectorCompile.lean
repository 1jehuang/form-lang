import FormLang.Stage2.NamedVectorEdges

/-!
# The vector path of `bootstrap/registers.form`, from bytes to publication

The algorithm returns a prefix of plan words and the following decimal
Sys A text, without a final newline. The text limit starts after the
prefix. Rejection means no published total, not a claim that the guest
has erased its intermediate writes or cleared the prefix-length word
again after a late failure. Inputs without a vector declaration belong
to the separate scalar grammar in `NamedControl`.
-/
namespace FormLang.Stage2.NamedVector
open Isa
open NamedScalar (sysA)
open NamedParse (Bytes)
open Simd.Relocation (Row reserve)
open Simd.Relocation.VectorPlan (cells plans)

def Program.text (p : Program) := sysA (reserve p.image)

/-- The source, not a successful scan, label pass or relocation result.
`Parsed` includes the typed declaration proof in `p.toHeader`. -/
structure Admitted (xs : Bytes) (p : Program) : Prop where
  parsed : Parsed xs p
  checked : Checked p
  output : p.text.length ≤ Resource.maxText

def compile (xs : Bytes) : Option (List Row) :=
  (parse xs).bind fun p => (lower p).filter fun image =>
    decide ((sysA (reserve image)).length ≤ Resource.maxText)

/-- The plan records in wire order and the following Sys bytes. The stage
places the concatenation at 1048576. Both lengths are in host cells. -/
def translate (xs : Bytes) : Option (List Nat × Bytes) :=
  (compile xs).map fun image => (cells image, sysA (reserve image))

variable {xs text : Bytes} {p : Program} {image : List Row} {ws : List Nat}

/-- Every statement, atom and slot starts below the strict final `pc`
limit, since the input and output cursors only advance. -/
theorem Admitted.lowered (h : Admitted xs p) : lower p = some p.image := by
  have room := NamedScalar.pc_bound (code := reserve p.image) h.output
  rw [p.count_eq] at room
  exact lower_iff.mpr ⟨h.checked, by omega, rfl⟩

theorem compile_iff : compile xs = some image ↔ ∃ p, Admitted xs p ∧ image = p.image := by
  simp only [compile, Option.bind_eq_some_iff, parse_iff, Option.filter_eq_some_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨p, parsed, hit, fit⟩
    obtain ⟨checked, _, rfl⟩ := lower_iff.mp hit
    exact ⟨p, ⟨parsed, checked, fit⟩, rfl⟩
  · rintro ⟨p, h, rfl⟩; exact ⟨p, h.parsed, h.lowered, h.output⟩

theorem compile_reject : compile xs = none ↔ ¬∃ p, Admitted xs p := by
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · rintro no ⟨p, h⟩; exact no _ (compile_iff.mpr ⟨p, h, rfl⟩)
  · intro no image ok
    obtain ⟨p, h, _⟩ := compile_iff.mp ok
    exact no ⟨p, h⟩

/-- The returned prefix is exactly VINIT followed by the vector records
in source order. The scalar suffix includes every reservation. -/
theorem translate_iff : translate xs = some (ws, text) ↔
    ∃ p, Admitted xs p ∧ ws = p.records ∧ text = p.text := by
  rw [translate, Option.map_eq_some_iff]
  constructor
  · rintro ⟨image, ok, eq⟩
    obtain ⟨p, h, rfl⟩ := compile_iff.mp ok
    cases eq; exact ⟨p, h, p.cells_eq, rfl⟩
  · rintro ⟨p, h, rfl, rfl⟩
    exact ⟨_, compile_iff.mpr ⟨p, h, rfl⟩, Prod.ext p.cells_eq rfl⟩

theorem translate_reject : translate xs = none ↔ ¬∃ p, Admitted xs p := by
  simp [translate, compile_reject]

theorem Parsed.reject (h : Parsed xs p) :
    translate xs = none ↔ ¬Checked p ∨ Resource.maxText < p.text.length := by
  rw [translate_reject]
  constructor
  · intro no
    by_cases ok : Checked p
    · exact .inr (Nat.lt_of_not_ge fun fit => no ⟨p, h, ok, fit⟩)
    · exact .inl ok
  · rintro bad ⟨q, yes⟩
    cases h.unique yes.parsed
    exact bad.elim (· yes.checked) (Nat.not_lt_of_ge yes.output)

theorem Admitted.published (h : Admitted xs p) : translate xs = some (p.records, p.text) :=
  translate_iff.mpr ⟨_, h, rfl, rfl⟩

theorem Admitted.capacity (h : Admitted xs p) : (assemble (reserve p.image)).length ≤ 65536 := by
  rw [assemble_length, p.count_eq]
  have := (lower_iff.mp h.lowered).2.1
  omega

/-- Header count at 524285, total at 524287 and the host's word-alignment
and remaining-text checks all follow from the one decimal output bound. -/
theorem publication_bounds (ok : translate xs = some (ws, text)) :
    4 ≤ ws.length ∧ ws.length ≤ 65536 ∧ ws.length % 4 = 0 ∧
    0 < text.length ∧ text.length ≤ 131072 ∧ (ws ++ text).length ≤ 196608 := by
  obtain ⟨p, h, rfl, rfl⟩ := translate_iff.mp ok
  obtain ⟨pos, cap, _⟩ := h.checked.valid.capacities h.capacity
  rw [p.cells_eq] at pos cap
  have aligned : p.records.length % 4 = 0 := by
    rw [← p.cells_eq, Simd.Relocation.VectorPlan.cells, Simd.Relocation.VectorPlan.plan_length]; omega
  have fit := h.output
  unfold Resource.maxText at fit
  exact ⟨pos, cap, aligned, by simp [Program.text, sysA], fit, by rw [List.length_append]; omega⟩

theorem Admitted.scalar (h : Admitted xs p) :
    Front.parse p.text = some (.asm (reserve p.image)) ∧
    NamedControl.Certified (reserve p.image) ∧ Validated.WordsFit p.text :=
  ⟨NamedScalar.parse_sysA _, certified h.lowered, (certified h.lowered).sysA_words⟩

/-- The actual fetched Sys compiler reads precisely the emitted suffix
and produces the reserved ISA stream. Together with the prefix, the
consumer recovers the exact mixed row sequence, no side table of tags. -/
theorem Admitted.fetched (h : Admitted xs p) (compiler : MSt) :
    let initial := {compiler with mem := loadImg compiler.mem Front.TXT (p.text ++ [0])}
    ∃ out cost, NativeBootstrap.FetchRun initial NativeBootstrap.entryPC out cost ∧
      out.mem LENW = SelfHost.OUT + 4 * p.count ∧
      let count := out.mem LENW - SelfHost.OUT
      let words := HostPacking.unpack 8 (Artifact.dump out.mem count) count
      words = assemble (reserve p.image) ∧
      Simd.Relocation.VectorPlan.admit p.records words = some p.image := by
  obtain ⟨_, _, codes, span⟩ := NamedScalar.framed (code := reserve p.image) h.output
  have loaded := (NativeBootstrap.load_text span compiler).2
  rw [codes] at loaded
  obtain ⟨out, cost, path, data, stop, _⟩ := NativeBootstrap.accepted loaded h.scalar.1 h.scalar.2.2
  change SelfHost.At out.mem SelfHost.OUT (assemble (reserve p.image)) at data
  change out.mem LENW = SelfHost.OUT + (assemble (reserve p.image)).length at stop
  have pack : HostPacking.pack 8 (assemble (reserve p.image)) =
      some ((assemble (reserve p.image)).flatMap (Backend.Rv64.le · 8)) :=
    HostPacking.pack_exact.mpr ⟨by decide, h.scalar.2.1.image_words, rfl⟩
  refine ⟨_, _, StepsF.of_steps (fetchW_load _ _ _) path, by rw [stop, assemble_length, p.count_eq], ?_⟩
  dsimp only
  rw [stop, Nat.add_sub_cancel_left, Artifact.dump_exact data, HostPacking.unpack_pack pack]
  exact ⟨rfl, admit h.lowered⟩

end FormLang.Stage2.NamedVector
