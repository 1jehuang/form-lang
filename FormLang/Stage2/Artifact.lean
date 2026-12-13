import FormLang.Stage2.PrefixCheck
import FormLang.Stage2.Resource
import FormLang.Backend.Rv64

/-! Byte strings and single-file publication for the bootstrap adapter.

Files contain arbitrary bytes, not Unicode code points. The OS boundary is a
private completed dump, a fresh sibling stage, exact readback, and a single
atomic POSIX rename with no concurrent writers. We model errors before and at
rename, not power failure. Python, QEMU, and the OS are not verified here.
-/
namespace FormLang.Stage2.Artifact
open Front Isa SelfHost Backend.Rv64

abbrev Bytes := List UInt8

def codes (data : Bytes) := data.map UInt8.toNat

def framed (data : Bytes) : Bytes :=
  (data ++ [0]).flatMap fun c => [c,0,0,0,0,0,0,0]

/-- Decode precisely the zero-extended little-endian byte cells of txt.bin. -/
def cells : Bytes → Option (List Nat)
  | [] => some []
  | c :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: rest =>
    (cells rest).map (c.toNat :: ·)
  | _ => none

theorem cells_framed (data : Bytes) :
    cells (framed data) = some (codes data ++ [0]) := by
  induction data with
  | nil => rfl
  | cons c cs ih =>
    change cells (c :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: framed cs) = _
    rw [cells, ih]; rfl

/-- Adapter span check, before checking the statement prefix. -/
def input (data : Bytes) : Option Bytes :=
  if 0 < data.length ∧ data.length ≤ Resource.maxText ∧ 0 ∉ data then some (framed data) else none

private theorem loaded (m : Nat → Nat) (ws : List Nat) :
    At (loadImg m TXT ws) TXT ws := by
  intro i hi
  simp [loadImg, hi]

/-- Start with the file bytes, not a hypothesized well-formed text memory.
Admission is only a span check. The prefix scanner may still reject the text. -/
theorem text_checked {data file : Bytes} (ok : input data = some file) (st : MSt) :
    ∃ ws, cells file = some ws ∧ ws = codes data ++ [0] ∧
    let start := {st with mem := loadImg st.mem TXT ws}
    match PrefixCheck.scan 1 (lex (codes data)) with
    | none => parse (codes data) = none
    | some _ => ∃ out cost,
      StepsF (fetchW (loadImg start.mem OUT (assemble (compile pipeline))) OUT
        (compile pipeline).length) 0 start (compile pipeline).length out cost ∧
      match parse (codes data) with
      | none => out.mem LENW = 0
      | some p => At out.mem OUT (assemble (compile p)) ∧
          out.mem LENW = OUT + (assemble (compile p)).length := by
  unfold input at ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨_, cells_framed data, rfl, ?_⟩
    apply PrefixCheck.checked
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      intro hz
      have : b = 0 := UInt8.toNat_inj.mp hz
      exact h.2.2 (this ▸ hb)
    · exact loaded _ _
    · simp only [TXT, IN, codes, List.length_map]; unfold Resource.maxText at h; omega
  · contradiction

/-- Read exactly the words selected by the validated output cursor. -/
def dump (m : Nat → Nat) (count : Nat) : Bytes :=
  (List.range count).flatMap fun i => le (m (OUT + i)) 8

theorem dump_exact {m : Nat → Nat} {ws : List Nat} (h : At m OUT ws) :
    dump m ws.length = ws.flatMap (le · 8) := by
  have eq : (List.range ws.length).map (fun i => m (OUT + i)) = ws := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simpa using h i hi
  unfold dump
  conv => rhs; rhs; rw [← eq]
  rw [List.flatMap_map]

/-- The only operation on the destination is the last rename. `none` at the
source stands for rejection or a read error, at the stage for a write, flush,
close or readback error. A present stage is its observed contents. -/
def publish (prior source stage : Option Bytes) (expected : Nat) (renameOK : Bool) :
    Bool × Option Bytes :=
  match source, stage with
  | some src, some tmp =>
    if src.length = expected ∧ tmp = src then
      if renameOK then (true, some tmp) else (false, prior)
    else (false, prior)
  | _, _ => (false, prior)

theorem preserve (prior source stage : Option Bytes) (n : Nat) (r : Bool) :
    (publish prior source stage n r).1 = false →
      (publish prior source stage n r).2 = prior := by
  unfold publish
  repeat' first | split | simp

theorem publication (prior source stage : Option Bytes) (n : Nat) (r : Bool) (out : Option Bytes) :
    publish prior source stage n r = (true, out) ↔
      ∃ bs, source = some bs ∧ bs.length = n ∧ stage = some bs ∧ r = true ∧ out = some bs := by
  cases source <;> cases stage <;> simp [publish]
  split
  · rename_i h; simp [h.1,h.2]; cases r <;> simp [eq_comm]
  · rename_i h; simp; intro a b; exact (h ⟨a,b⟩).elim

/-- The loader checks the cursor before requesting any bytes. A zero cursor
denotes rejection, while `OUT` denotes a successful empty program. -/
def finish (m : Nat → Nat) (size : Nat) (prior stage : Option Bytes) (renameOK : Bool) :=
  let stop := m LENW
  let count := stop - OUT
  if OUT ≤ stop ∧ stop ≤ OUT + 4 * size ∧ count % 4 = 0 then
    publish prior (some (dump m count)) stage (8 * count) renameOK
  else (false, prior)

theorem rejected {m : Nat → Nat} (h : m LENW = 0) (size : Nat)
    (prior stage : Option Bytes) (r : Bool) : finish m size prior stage r = (false, prior) := by
  simp [finish, h, OUT]

private theorem byte_length (ws : List Nat) : (ws.flatMap (le · 8)).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [le]; omega

/-- A correctly produced image is published byte-for-byte or the old file is
preserved. Covers a failed stage, mismatched readback and failed rename. -/
theorem finish_exact {m : Nat → Nat} {p : Stmt} {size : Nat}
    (imageOK : At m OUT (assemble (compile p)))
    (cursor : m LENW = OUT + (assemble (compile p)).length)
    (bound : (compile p).length ≤ size)
    (prior stage : Option Bytes) (r : Bool) :
    let bytes := (assemble (compile p)).flatMap (le · 8)
    finish m size prior stage r =
      if stage = some bytes ∧ r then (true, some bytes) else (false, prior) := by
  have span : OUT ≤ m LENW ∧ m LENW ≤ OUT + 4 * size ∧ (m LENW - OUT) % 4 = 0 := by
    rw [cursor, assemble_length]; omega
  unfold finish
  dsimp only
  rw [ite_eq_left span, cursor, Nat.add_sub_cancel_left, dump_exact imageOK]
  cases stage <;> cases r <;> simp only [publish, byte_length] <;> simp <;> split <;> simp_all

/-- File-level reference behavior, including errors before the first write. -/
def reference (data : Bytes) (prior stage : Option Bytes) (r : Bool) : Bool × Option Bytes :=
  if input data = none then (false, prior) else
  match parse (codes data) with
  | none => (false, prior)
  | some p =>
    let bytes := (assemble (compile p)).flatMap (le · 8)
    if stage = some bytes ∧ r then
      (true, some bytes) else (false, prior)

/-- All source files under the `PrefixCheck` + Form ISA model, not the
separate native guest or finite-word implementation. Either a preflight rejects,
or the fetched Form compiler runs and the cursor-driven publisher implements
the file reference, for every stage result and rename outcome. -/
theorem file_contract (data : Bytes) (st : MSt) (prior stage : Option Bytes) (r : Bool) :
    match (input data).bind cells, PrefixCheck.scan 1 (lex (codes data)) with
    | some ws, some _ =>
      let start := {st with mem := loadImg st.mem TXT ws}
      ∃ out cost, StepsF (fetchW (loadImg start.mem OUT (assemble (compile pipeline))) OUT
        (compile pipeline).length) 0 start (compile pipeline).length out cost ∧
        finish out.mem data.length prior stage r = reference data prior stage r
    | _, _ => reference data prior stage r = (false, prior) := by
  cases hi : input data with
  | none => simp [reference, hi]
  | some file =>
    obtain ⟨ws, hc, _, run⟩ := text_checked hi st
    simp only [Option.bind_some, hc, reference, hi, reduceCtorEq, ↓reduceIte]
    dsimp only at run
    cases hs : PrefixCheck.scan 1 (lex (codes data)) <;> rw [hs] at run
    · simp [show parse (codes data) = none from run]
    obtain ⟨out, cost, steps, result⟩ := run
    refine ⟨out, cost, steps, ?_⟩
    cases hp : parse (codes data) <;> rw [hp] at result
    · exact rejected result _ _ _ _
    rename_i p
    obtain ⟨imageOK, cursor⟩ := result
    have bound : (compile p).length ≤ data.length := by
      simpa [codes] using (Resource.parse_bounds hp).2.1
    exact finish_exact imageOK cursor bound prior stage r

/-- Narrowing the native guest's entire ELF, after the count is validated.
No high bits are silently truncated. `none` represents a failed uint32 pack. -/
def packElf (ws : List Nat) : Option Bytes :=
  if ws.all (· < 2^32) then some (words32 ws) else none

theorem packElf_exact (ws : List Nat) (bytes : Bytes) :
    packElf ws = some bytes ↔ (∀ w ∈ ws, w < 2^32) ∧ bytes = words32 ws := by
  simp [packElf, List.all_eq_true]
  exact fun _ => eq_comm

end FormLang.Stage2.Artifact
