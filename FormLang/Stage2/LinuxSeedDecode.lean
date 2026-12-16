import FormLang.Stage2.LinuxSeedLayout

/-! Recover the modules in physical order from the ELF alone. No source
manifest, expected offsets, digest or program witnesses are supplied to
`decode`. Re-encoding is essential: a plausible instruction recovered from
a damaged or incompletely parsed slot is not evidence of acceptance. -/
namespace FormLang.Stage2.LinuxSeed
open Isa
open Artifact (Bytes)

private def walk (entries : List Nat) (stop : Nat) : Nat → Nat → List Nat → List Module × List Nat
  | 0, _, ws => ([], ws)
  | fuel+1, ip, ws =>
    if ip < stop then
      let (code, tail) := readCode ws
      let m : Module := ⟨entries.findIdx (· == imageBase + ip), code⟩
      let (ms, resources) := walk entries stop fuel (ip + m.size) tail
      (m :: ms, resources)
    else ([], ws)

private theorem walk_emit (pre ms : List Module) (fuel : Nat) (resources : List Nat)
    (nodup : ((pre ++ ms).map Module.slot).Nodup) (ok : ∀ m ∈ ms, m.Valid)
    (enough : ms.length ≤ fuel) :
    walk (table (pre ++ ms)) (offset (pre ++ ms)) fuel (offset pre)
      (emitModules (offset pre) ms ++ resources) = (ms, resources) := by
  induction ms generalizing pre fuel with
  | nil => cases fuel <;> simp [walk, emitModules]
  | cons m ms ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      rw [List.forall_mem_cons] at ok
      have next : offset (pre ++ [m]) = offset pre + m.size := by
        simp only [offset, span_append, span_cons, show span [] = 0 from rfl]; omega
      have lt : offset pre < offset (pre ++ m :: ms) := by
        simp only [offset, span_append, span_cons, Module.size]; omega
      have tail := ih (pre ++ [m]) n (by simpa using nodup) ok.2 (by simpa using enough)
      rw [next, List.append_assoc, List.singleton_append] at tail
      rw [walk, ite_eq_left lt, emitModules, List.append_assoc, List.cons_append,
        readCode_emit ok.1.2.2.2]
      simp only [find_slot ok.1 nodup, tail]

/-- Entries start at word 256, selected by ID, never by manifest position. -/
def readTable (ws : List Nat) : List Nat := (ws.drop 256).take 64

theorem readTable_layout (b : Bundle) : readTable (layout b) = table b.modules := by
  rw [readTable, layout, List.append_assoc, List.append_assoc,
    List.drop_left' (preamble_length ..), List.take_left' (table_length _)]

private theorem body_layout (b : Bundle) :
    (layout b).drop 320 = emitModules 2560 b.modules ++ b.resources := by
  rw [layout, List.append_assoc, List.drop_left' (by
    rw [List.length_append, preamble_length, table_length])]

private theorem pointer_layout (b : Bundle) :
    (layout b)[128]? = some (imageBase + offset b.modules) := by
  rw [layout, List.append_assoc, List.append_assoc, List.getElem?_append_left
    (by rw [preamble_length]; decide), preamble_ptr]

private def candidate (fuel : Nat) (ws : List Nat) : Bundle :=
  let stop := ws[128]?.getD 0 - imageBase
  let (ms, resources) := walk (readTable ws) stop fuel 2560 (ws.drop 320)
  ⟨ms, resources⟩

private theorem candidate_layout {b} (ok : Bundle.Valid b) (fuel : Nat)
    (more : b.modules.length ≤ fuel) : candidate fuel (layout b) = b := by
  have walkOK := walk_emit [] b.modules fuel b.resources ok.unique ok.modules more
  simp only [List.nil_append, show offset [] = 2560 from rfl] at walkOK
  simp only [candidate, readTable_layout, body_layout, pointer_layout, Option.getD_some,
    Nat.add_sub_cancel_left, walkOK]

/-- Reject undersize, oversize and unaligned files before walking the
image. Validate recovered IDs, records, branch targets and resources,
then compare every byte, including unused and padding bytes. -/
def decode (bs : Bytes) : Option Bundle :=
  if 2560 ≤ bs.length ∧ bs.length ≤ 6400000 ∧ bs.length % 8 = 0 then
    let b := candidate 64 (unpack bs)
    if b.check && bs == serialize b then some b else none
  else none

theorem roundtrip {b} (ok : Bundle.Valid b) : decode (serialize b) = some b := by
  have size := ok.bounds
  have aligned : (serialize b).length % 8 = 0 := by rw [serialize, bytes_length]; omega
  rw [decode, ite_eq_left ⟨by rw [serialize_length]; exact size.1,
    by rw [serialize_length]; exact size.2.1, aligned⟩, unpack_serialize ok,
    candidate_layout ok 64 ok.fuel]
  simp [(Bundle.check_iff b).mpr ok]

/-- Exact language recognized, in both directions. In particular no
premise that the candidate equals an expected module is needed. -/
theorem decode_exact {bs b} : decode bs = some b ↔ b.Valid ∧ bs = serialize b := by
  constructor
  · intro h
    simp only [decode, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
      Bundle.check_iff, beq_iff_eq] at h
    exact h.2.2 ▸ h.2.1
  · rintro ⟨ok,rfl⟩; exact roundtrip ok

theorem reject_exact {bs} : decode bs = none ↔ ∀ b : Bundle, b.Valid → bs ≠ serialize b := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, decode_exact, not_and]

theorem serialize_injective {b c} (hb : Bundle.Valid b) (hc : Bundle.Valid c)
    (same : serialize b = serialize c) : b = c := by
  have := congrArg decode same
  rwa [roundtrip hb, roundtrip hc, Option.some.injEq] at this

/-- Look up the actual module address at the fixed table index, not an
offset guessed from another record. -/
def address (bs : Bytes) (id : Nat) : Option Nat := (readTable (unpack bs))[id]?

theorem address_at {bs b id} (ok : decode bs = some b) (idx : id < 64) :
    address bs id = some (entry 2560 b.modules id) := by
  obtain ⟨valid, rfl⟩ := decode_exact.mp ok
  rw [address, unpack_serialize valid, readTable_layout, table_at _ _ idx]

theorem address_zero {bs b id} (ok : decode bs = some b) (idx : id < 64) :
    address bs id = some 0 ↔ id ∉ b.modules.map Module.slot := by
  rw [address_at ok idx, Option.some.injEq, entry_zero]

theorem address_boundary {bs b pre m post} (ok : decode bs = some b)
    (order : b.modules = pre ++ m :: post) :
    address bs m.slot = some (imageBase + offset pre) := by
  have valid := (decode_exact.mp ok).1
  have bound := (valid.modules m (by simp [order])).2.1
  rw [address_at ok (Nat.lt_succ_of_le bound), order]
  exact congrArg some ((entry_boundary (order ▸ valid.unique) 2560 _).mpr rfl)

/-- Every nonzero table pointer names the first byte of exactly the module
at that ID, not a slot in its interior or in the resource region. -/
theorem address_iff {bs b id ptr} (ok : decode bs = some b) (nz : ptr ≠ 0) :
    address bs id = some ptr ↔
      ∃ pre m post, b.modules = pre ++ m :: post ∧ m.slot = id ∧ ptr = imageBase + offset pre := by
  constructor
  · intro h
    have idx : id < 64 := by
      obtain ⟨valid, rfl⟩ := decode_exact.mp ok
      rw [address, unpack_serialize valid, readTable_layout] at h
      obtain ⟨idx, _⟩ := List.getElem?_eq_some_iff.mp h
      rwa [table_length] at idx
    have has : id ∈ b.modules.map Module.slot := by
      apply Decidable.byContradiction
      intro missing
      rw [(address_zero ok idx).mpr missing] at h
      exact nz (Option.some.inj h.symm)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp has
    obtain ⟨pre,post,order⟩ := List.append_of_mem hm
    exact ⟨pre,m,post,order,rfl,Option.some.inj (h.symm.trans (address_boundary ok order))⟩
  · rintro ⟨pre,m,post,order,rfl,rfl⟩
    exact address_boundary ok order

/-- Direct read starting at the table pointer. Only meaningful on a file
accepted by `decode`. No traversal of preceding instruction slots. -/
def extract (bs : Bytes) (id : Nat) : Option (List Instr) := do
  let ptr ← address bs id
  if ptr = 0 then none else some (readCode ((unpack bs).drop ((ptr-imageBase)/8))).1

private theorem from_entry {b pre m post} (ok : Bundle.Valid b)
    (order : b.modules = pre ++ m :: post) :
    (readCode ((layout b).drop (offset pre / 8))).1 = m.code := by
  let left := preamble b.size (imageBase + offset b.modules) b.resources.length ++ table b.modules ++
    emitModules 2560 pre
  have len : left.length = offset pre / 8 := by
    simp only [left, List.length_append, preamble_length, table_length, offset]
    have := emitModules_length 2560 pre; omega
  have eq : layout b = left ++ (emitModules (offset pre) (m :: post) ++ b.resources) := by
    simp only [layout, left, order, emitModules_append, offset, List.append_assoc]
  rw [eq, List.drop_left' len, emitModules, List.append_assoc, List.cons_append,
    readCode_emit (ok.modules m (by simp [order])).2.2.2]

theorem extract_exact {bs b id code} (ok : decode bs = some b) :
    extract bs id = some code ↔ (⟨id, code⟩ : Module) ∈ b.modules := by
  have valid := (decode_exact.mp ok).1
  have words : unpack bs = layout b := by rw [(decode_exact.mp ok).2, unpack_serialize valid]
  constructor
  · intro h
    obtain ⟨ptr, ptrOk, h⟩ := Option.bind_eq_some_iff.mp h
    have nz : ptr ≠ 0 := by intro zero; simp [zero] at h
    obtain ⟨pre,m,post,order,rfl,rfl⟩ := (address_iff ok nz).mp ptrOk
    simp [words, imageBase, from_entry valid order] at h
    subst code; simp [order]
  · intro mem
    obtain ⟨pre,post,order⟩ := List.append_of_mem mem
    rw [extract, address_boundary ok order]
    simp [words, imageBase, from_entry valid order]

end FormLang.Stage2.LinuxSeed
