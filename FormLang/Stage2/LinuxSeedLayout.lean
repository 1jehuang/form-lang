import FormLang.Stage2.LinuxSeedHeader
import FormLang.Stage2.LinuxSeedCode

/-! Canonical layout of the Linux seed. Modules are in physical emission
order, not assumed sorted. Each id is unique and names precisely one entry.
All counts are in words on the input frame, bytes for file offsets. -/
namespace FormLang.Stage2.LinuxSeed
open Isa
open Artifact (Bytes)

structure Module where
  slot : Nat
  code : List Instr

def Module.host (m : Module) : Bool := decide (20 ≤ m.slot)
def Module.size (m : Module) := 40*m.code.length + 8

def Module.Valid (m : Module) : Prop := 7 ≤ m.slot ∧ m.slot ≤ 63 ∧ 0 < m.code.length ∧
    checkCode m.code.length 0 m.code = true

instance (m : Module) : Decidable m.Valid := by unfold Module.Valid; infer_instance

structure Bundle where
  modules : List Module
  resources : List Nat

def records : List Module → Nat
  | [] => 0
  | m :: ms => m.code.length + records ms

theorem records_append (ms ns) : records (ms ++ ns) = records ms + records ns := by
  induction ms <;> simp [records, *, Nat.add_assoc]

/-- Five output words per input instruction plus a whole RET word per module. -/
def span (ms : List Module) := 40 * records ms + 8 * ms.length

theorem span_cons (m ms) : span (m :: ms) = m.size + span ms := by
  simp only [span, records, Module.size, List.length_cons]; omega

theorem span_append (ms ns) : span (ms ++ ns) = span ms + span ns := by
  simp only [span, records_append, List.length_append]; omega

def offset (before : List Module) := 2560 + span before

def Bundle.size (b : Bundle) := offset b.modules + 8*b.resources.length

/-- The final two words are the zero ID and resource count. `linux.form`
permits an empty resource list. A caller may additionally pin the resource file. -/
def Bundle.inputWords (b : Bundle) :=
  4*records b.modules + 2*b.modules.length + 2 + b.resources.length

structure Bundle.Valid (b : Bundle) : Prop where
  unique : (b.modules.map Module.slot).Nodup
  driver : 22 ∈ b.modules.map Module.slot
  modules : ∀ m ∈ b.modules, m.Valid
  count : b.resources.length ≤ 32768
  ascii : ∀ w ∈ b.resources, 0 < w ∧ w ≤ 127
  space : b.inputWords ≤ 524288

def Bundle.check (b : Bundle) : Bool :=
  decide (b.modules.map Module.slot).Nodup && (b.modules.map Module.slot).contains 22 &&
  b.modules.all (fun m => decide m.Valid) && decide (b.resources.length ≤ 32768) &&
  b.resources.all (fun w => decide (0 < w ∧ w ≤ 127)) && decide (b.inputWords ≤ 524288)

theorem Bundle.check_iff (b : Bundle) : b.check = true ↔ b.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.all_eq_true]
  exact ⟨fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨⟨⟨⟨⟨h.unique,h.driver⟩,h.modules⟩,h.count⟩,h.ascii⟩,h.space⟩⟩

theorem Bundle.Valid.fuel {b} (ok : Bundle.Valid b) : b.modules.length ≤ 64 := by
  have sub : b.modules.map Module.slot ⊆ List.range 64 := by
    intro id mem
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (Nat.lt_succ_of_le (ok.modules m hm).2.1)
  simpa using ok.unique.length_le_of_subset sub

/-- Even the largest valid frame fits the backend's 800000-word output
buffer. No file address used by the emitter reaches the RW mapping. -/
theorem Bundle.Valid.bounds {b} (ok : Bundle.Valid b) :
    2560 ≤ b.size ∧ b.size ≤ 800000*8 ∧ imageBase + b.size < hostBase := by
  have := ok.space
  unfold Bundle.inputWords at this
  unfold Bundle.size offset span imageBase hostBase
  omega

/-- Reserved and absent IDs have a zero entry. -/
def entry : Nat → List Module → Nat → Nat
  | _, [], _ => 0
  | ip, m :: ms, id => if id = m.slot then imageBase + ip else entry (ip + m.size) ms id

def table (ms : List Module) := (List.range 64).map (entry 2560 ms)

theorem table_length (ms) : (table ms).length = 64 := by simp [table]

theorem table_at (ms) (id : Nat) (h : id < 64) :
    (table ms)[id]? = some (entry 2560 ms id) := by
  rw [table, List.getElem?_map, List.getElem?_range h]; rfl

theorem entry_zero (ip ms id) : entry ip ms id = 0 ↔ id ∉ ms.map Module.slot := by
  induction ms generalizing ip with
  | nil => simp [entry]
  | cons m ms ih =>
    rw [entry]; split
    · rename_i eq; simp [eq, imageBase]
    · rename_i ne; simp [ne, ih]

theorem entry_range (ip ms id) : entry ip ms id = 0 ∨
    imageBase + ip ≤ entry ip ms id ∧ entry ip ms id < imageBase + ip + span ms := by
  induction ms generalizing ip with
  | nil => exact .inl rfl
  | cons m ms ih =>
    rw [entry, span_cons]
    split
    · unfold Module.size; omega
    · have := ih (ip+m.size); omega

/-- Conversely, at each physical boundary the only table entry with that
address is the corresponding ID. This also rules out earlier aliases. -/
theorem entry_boundary {pre m post} (nodup : ((pre ++ m :: post).map Module.slot).Nodup)
    (ip id : Nat) :
    entry ip (pre ++ m :: post) id = imageBase + (ip + span pre) ↔ id = m.slot := by
  induction pre generalizing ip with
  | nil =>
    rw [List.nil_append, entry]
    change (if id = m.slot then _ else _) = imageBase + (ip + 0) ↔ _
    split
    · simp_all
    · have := entry_range (ip+m.size) post id
      unfold imageBase Module.size at *; omega
  | cons a pre ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at nodup
    rw [List.cons_append, entry, span_cons]
    split
    · have ne : a.slot ≠ m.slot := by
        intro eq; exact nodup.1 (by simp [eq])
      unfold Module.size; omega
    · rw [← Nat.add_assoc ip a.size, ih nodup.2]

theorem find_slot {pre m post} (ok : Module.Valid m)
    (nodup : ((pre ++ m :: post).map Module.slot).Nodup) :
    (table (pre ++ m :: post)).findIdx (· == imageBase + offset pre) = m.slot := by
  have hi : m.slot < (table (pre ++ m :: post)).length := by
    rw [table_length]; exact Nat.lt_succ_of_le ok.2.1
  rw [List.findIdx_eq hi]
  have get (j : Nat) (hj : j < (table (pre ++ m :: post)).length) :
      (table (pre ++ m :: post))[j] = entry 2560 (pre ++ m :: post) j := by
    unfold table at hj ⊢
    rw [List.getElem_map, List.getElem_range]
  constructor
  · rw [beq_iff_eq, get]
    exact (entry_boundary nodup 2560 _).mpr rfl
  · intro j lt
    rw [beq_eq_false_iff_ne, get]
    exact fun eq => (Nat.ne_of_lt lt) ((entry_boundary nodup 2560 _).mp eq)

def emitModules : Nat → List Module → List Nat
  | _, [] => []
  | ip, m :: ms => emitCode m.host ip m.code ++ 195 :: emitModules (ip+m.size) ms

theorem emitModules_length (ip ms) : 8 * (emitModules ip ms).length = span ms := by
  induction ms generalizing ip with
  | nil => rfl
  | cons m ms ih =>
    rw [emitModules, span_cons, List.length_append, List.length_cons, emitCode_length]
    have := ih (ip+m.size)
    unfold Module.size at *; omega

theorem emitModules_append (ip ms ns) :
    emitModules ip (ms ++ ns) = emitModules ip ms ++ emitModules (ip + span ms) ns := by
  induction ms generalizing ip with
  | nil => rfl
  | cons m ms ih =>
    rw [List.cons_append, emitModules, emitModules, ih, span_cons, Nat.add_assoc]
    simp only [List.append_assoc, List.cons_append]

private theorem emitModules_bounded {ms : List Module} (ok : ∀ m ∈ ms, m.Valid) (ip) :
    ∀ w ∈ emitModules ip ms, w < 2^64 := by
  induction ms generalizing ip with
  | nil => simp [emitModules]
  | cons m ms ih =>
    rw [List.forall_mem_cons] at ok
    rw [emitModules, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨emitCode_bounded ok.1.2.2.2 _ _, by decide, ih ok.2 _⟩

/-- Entire file, including all unfilled words and the resources, with no
uncovered prefix, inter-module gaps, alignment padding or suffix. -/
def layout (b : Bundle) : List Nat :=
  preamble b.size (imageBase + offset b.modules) b.resources.length ++ table b.modules ++
    emitModules 2560 b.modules ++ b.resources

def serialize (b : Bundle) : Bytes := bytes (layout b)

theorem serialize_length (b : Bundle) : (serialize b).length = b.size := by
  rw [serialize, bytes_length, layout]
  simp only [List.length_append, preamble_length, table_length, Bundle.size, offset]
  have := emitModules_length 2560 b.modules
  omega

theorem layout_bounded {b} (ok : Bundle.Valid b) : ∀ w ∈ layout b, w < 2^64 := by
  have lim := ok.bounds.2.1
  have ptr : imageBase + offset b.modules < 2^64 := by
    unfold Bundle.size at lim
    unfold imageBase; omega
  simp only [layout, List.forall_mem_append]
  refine ⟨⟨⟨preamble_bounded (by omega) ptr (by have := ok.count; omega), ?_⟩,
    emitModules_bounded ok.modules _⟩, ?_⟩
  · intro w mem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
    have := entry_range 2560 b.modules j
    unfold offset at ptr; omega
  · intro w mem; have := ok.ascii w mem; omega

theorem unpack_serialize {b} (ok : Bundle.Valid b) : unpack (serialize b) = layout b :=
  unpack_bytes (layout_bounded ok)

end FormLang.Stage2.LinuxSeed
