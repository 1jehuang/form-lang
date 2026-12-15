import FormLang.Simd.RelocationImage
import FormLang.Stage2.NativeDecode
import FormLang.Stage2.NativeWordBounds
import FormLang.Stage2.HostPacking

/-!
# In-place RVV substitution and scalar control transfers

`ScalarPayload` specifies the ordinary scalar relocation result that
`bootstrap/simd.form` receives. The proof recovers actual instruction
boundaries and words from that result. It does not assume that the scalar
input contains fences at the patch sites or correct branch displacements.
-/
namespace FormLang.Simd.Relocation
open Backend.Rv64 Stage2

/-- The ordinary two-pass scalar emitter, not the special straight-line
lowering with a virtual zero temporary. -/
structure ScalarPayload (p : List Row) (raw : List Nat) : Prop where
  normal : usesZeroTemp (reserve p) = false
  emitted : Reloc.words (reserve p) = .ok raw

/-- `none` inside a row means no store at this native word. -/
private def stores : Row → List (Option Nat)
  | .scalar ins => List.replicate (rvLen ins) none
  | .vector v => v.patch.map some

/-- The trailing `none` leaves the terminal ECALL untouched. The equality
of input and store-stream lengths is proved below, not an input condition. -/
def patched (p : List Row) (raw : List Nat) : List Nat :=
  List.zipWith (fun write word => write.getD word) (p.flatMap stores ++ [none]) raw

variable {p : List Row} {raw : List Nat} {i j k m : Nat} {ins : Isa.Instr}
  {code : List RInstr} {image : List (List Nat)} {e : Edge}

private theorem stores_length (r : Row) : (stores r).length = r.words := by
  cases r <;> simp [stores, Row.words]

private theorem stores_count (p : List Row) : (p.flatMap stores).length = (p.map Row.words).sum := by
  simp [List.length_flatMap, stores_length]

private theorem stores_at {r : Row} (src : p[i]? = some r) (hk : k < r.words) :
    (p.flatMap stores ++ [none])[offset p i + k]? = (stores r)[k]? := by
  have localSlot := flat_slot stores src (j := k) (by rw [stores_length]; exact hk)
  rw [stores_count] at localSlot
  have lt : offset p i + k < (p.flatMap stores).length := by
    have existsWord := List.getElem?_eq_getElem (show k < (stores r).length by
      rw [stores_length]; exact hk)
    exact (List.getElem?_eq_some_iff.mp (localSlot.trans existsWord)).choose
  rw [List.getElem?_append_left lt]; exact localSlot

/-- Every word of every scalar expansion is kept verbatim, not just its
first word. No hypothesis about the contents of the input is needed. -/
theorem patched_scalar (raw : List Nat) (src : p[i]? = some (.scalar ins)) (hk : k < rvLen ins) :
    (patched p raw)[offset p i + k]? = raw[offset p i + k]? := by
  rw [patched, List.getElem?_zipWith, stores_at src hk, stores, List.getElem?_replicate_of_lt hk]
  cases raw[offset p i + k]? <;> rfl

theorem ScalarPayload.lowered (ok : ScalarPayload p raw) :
    ∃ code, lowerA (reserve p) = .ok code ∧ raw = code.map RInstr.encode := by
  have input := ok.emitted
  rw [Reloc.words_eq] at input
  simp only [lower, lowerProgram, ok.normal, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at input
  split at input
  · contradiction
  rename_i code lowered
  exact ⟨code, lowered, (Except.ok.inj input).symm⟩

/-- Exact location of any scalar backend instruction chunk. -/
private theorem lower_slot (ok : lowerA (reserve p) = .ok code) (src : (reserve p)[i]? = some ins) :
    ∃ chunk, lowerI (reserve p) i ins = .ok chunk ∧
      ∀ k, k < chunk.length → code[start (reserve p) i + k]? = chunk[k]? := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp src
  obtain ⟨chunk, pre, post, lowered, layout, len⟩ :=
    (lowerFrom_layout _ _ _ _ ok).1 i lt
  rw [Nat.zero_add, eq] at lowered
  refine ⟨chunk, lowered, fun k hk => ?_⟩
  change pre.length = start (reserve p) i at len
  rw [layout, List.append_assoc, ← len, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hk]

/-- End-to-end sizes in words, including the terminal at `end`. -/
theorem ScalarPayload.size (ok : ScalarPayload p raw) :
    raw.length = offset p p.length + 1 ∧ (patched p raw).length = raw.length := by
  obtain ⟨xs, lowered, rfl⟩ := ok.lowered
  obtain ⟨pre, eq, len⟩ := (lowerFrom_layout _ _ _ _ lowered).2
  rw [reserve_words] at len
  simp [eq, len, patched, stores_length, offset]

/-- The lengths written to `[524285]` and `[524287]` on publication. -/
theorem frame_size (payload : ScalarPayload p raw) (ok : compact p = some image)
    (space : (Isa.assemble (reserve p)).length ≤ 65536) :
    image.flatten.length = 4 * p.length ∧
    (image.flatten ++ patched p raw).length = 4 * p.length + raw.length ∧
    (image.flatten ++ patched p raw).length ≤ 65536 + 241664 := by
  rw [List.length_append, (compact_size ok).2, payload.size.2, payload.size.1]
  obtain ⟨bound, _, limit⟩ := capacities space
  omega

theorem ScalarPayload.terminal (ok : ScalarPayload p raw) :
    raw[offset p p.length]? = some 115 ∧ (patched p raw)[offset p p.length]? = some 115 := by
  have tail : raw[offset p p.length]? = some 115 := by
    obtain ⟨xs, lowered, rfl⟩ := ok.lowered
    obtain ⟨pre, eq, len⟩ := (lowerFrom_layout _ _ _ _ lowered).2
    rw [reserve_words] at len
    rw [eq, List.getElem?_map, offset, List.take_length, ← len,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  refine ⟨tail, ?_⟩
  have last : (p.flatMap stores).length = offset p p.length := by
    rw [stores_count, offset, List.take_length]
  rw [patched, List.getElem?_zipWith, tail, List.getElem?_append_right (Nat.le_of_eq last),
    last, Nat.sub_self]
  rfl

/-- The old word is exactly the `validate` sentinel, and each new word
is exactly the corresponding write at `patch`. No changed row boundary. -/
theorem ScalarPayload.vector (ok : ScalarPayload p raw) {v : Plan}
    (src : p[i]? = some (.vector v)) (hk : k < v.width) :
    raw[offset p i + k]? = some 301990003 ∧
    (patched p raw)[offset p i + k]? = v.patch[k]? := by
  have fence : raw[offset p i + k]? = some 301990003 := by
    obtain ⟨xs, lowered, rfl⟩ := ok.lowered
    obtain ⟨chunk, emit, slot⟩ := lower_slot lowered (reserve_fence src hk)
    change Except.ok [RInstr.sfence] = Except.ok chunk at emit
    cases emit
    have first := slot 0 Nat.zero_lt_one
    rw [Nat.add_zero, start_fence src (Nat.le_of_lt hk)] at first
    rw [List.getElem?_map, first]
    rfl
  have inside : k < v.patch.length := by rw [v.patch_length]; exact hk
  refine ⟨fence, ?_⟩
  rw [patched, List.getElem?_zipWith, fence, stores_at src inside, stores, List.getElem?_map,
    List.getElem?_eq_getElem inside]
  rfl

/-- The opcode-specific checks at `scalar_words` and its successors. -/
def WidthOK (ins : Isa.Instr) (width : Nat) : Prop :=
  0 < width ∧ width ≤ 8 ∧ match ins with
    | .basic (.li ..) => True
    | .basic (.sub ..) => width = 4
    | .basic (.ld ..) | .basic (.st ..) => width = 3
    | _ => width = 1

private theorem literal_no_fence (d fuel : Nat) (x : Int) : RInstr.sfence ∉ liS d fuel x := by
  induction fuel generalizing x with
  | zero => simp [liS]
  | succ fuel ih =>
    rw [liS]
    split
    · simp
    split <;> dsimp only <;> split <;> simp [ih]

private theorem scalar_shape {chunk : List RInstr} (notFence : ins ≠ .basic .fence)
    (emit : lowerI (reserve p) i ins = .ok chunk) :
    WidthOK ins (rvLen ins) ∧ RInstr.sfence ∉ chunk := by
  have bound := SysReloc.width_bound ins
  rw [← lowerI_len emit] at bound ⊢
  cases ins with
  | bz => obtain ⟨_, _, _, rfl⟩ := lowerI_bz emit; simp [WidthOK]
  | jmp => obtain ⟨_, _, rfl⟩ := lowerI_jmp emit; simp [WidthOK]
  | basic b =>
    change lowerB b = .ok chunk at emit
    cases b with
    | li =>
      obtain ⟨_, _, rfl⟩ := lowerB_li emit
      exact ⟨⟨liS_len_pos _ _ _ (by decide), bound, trivial⟩, literal_no_fence _ _ _⟩
    | add => obtain ⟨_, _, _, rfl⟩ := lowerB_add emit; simp [WidthOK]
    | sub => obtain ⟨_, _, _, rfl⟩ := lowerB_sub emit; simp [WidthOK]
    | ld => obtain ⟨_, _, rfl⟩ := lowerB_ld emit; simp [WidthOK]
    | st => obtain ⟨_, _, rfl⟩ := lowerB_st emit; simp [WidthOK]
    | fence => contradiction
    | ldw | stw => cases emit

/-- Recover the scalar width from two table loads and exclude a hidden
fence in *every* word, including inside a materialized constant. -/
theorem ScalarPayload.scalar (ok : ScalarPayload p raw) {s : Isa.MSt}
    (tab : SysReloc.Table (reserve p) NativePass.payload s)
    (src : p[i]? = some (.scalar ins)) (notFence : ins ≠ .basic .fence) :
    let width := s.mem (s.regs 11 + (oldPC p i + 1)) - s.mem (s.regs 11 + oldPC p i)
    WidthOK ins width ∧ ∀ k, k < width → ∃ w, raw[offset p i + k]? = some w ∧ w ≠ 301990003 := by
  rw [table_scalar tab src]
  obtain ⟨xs, lowered, rfl⟩ := ok.lowered
  obtain ⟨chunk, emit, slot⟩ := lower_slot lowered (reserve_scalar src)
  obtain ⟨width, clean⟩ := scalar_shape notFence emit
  refine ⟨width, fun k hk => ?_⟩
  have idx : k < chunk.length := by rw [lowerI_len emit]; exact hk
  have read := slot k idx
  rw [start_reserve, List.getElem?_eq_getElem idx] at read
  rw [List.getElem?_map, read, Option.map_some]
  refine ⟨_, rfl, fun bad => ?_⟩
  have decode := NativeDecode.lowerA_decode lowered _ (List.mem_iff_getElem?.mpr ⟨_, read⟩)
  rw [bad] at decode
  change some RInstr.sfence = some (NativeDecode.canonical chunk[k]) at decode
  have fence : chunk[k] = RInstr.sfence := by
    have eq := Option.some.inj decode
    cases instr : chunk[k] <;> rw [instr] at eq <;> try rfl
    all_goals simp [NativeDecode.canonical] at eq
    split at eq <;> contradiction
  exact clean (List.mem_iff_getElem.mpr ⟨k, idx, fence⟩)

/-- No patched word can fail the unsigned `copy` guard. Only the setup
count needs an additional bound, the register fields are already finite. -/
theorem ScalarPayload.bound (ok : ScalarPayload p raw)
    (groups : ∀ n, Row.vector (.init n) ∈ p → n ≤ 16) :
    ∀ w ∈ patched p raw, w < 2^32 := by
  intro w mem
  obtain ⟨idx, hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨action, old, write, read, rfl⟩ := List.getElem?_zipWith_eq_some.mp hit
  cases action with
  | none =>
    exact NativeWordBounds.words_bound ok.normal ok.emitted old (List.mem_iff_getElem?.mpr ⟨_, read⟩)
  | some word =>
    have slot := List.mem_iff_getElem?.mpr ⟨_, write⟩
    rcases List.mem_append.mp slot with inside | last
    · obtain ⟨row, member, cell⟩ := List.mem_flatMap.mp inside
      cases row with
      | scalar => simp [stores] at cell
      | vector v =>
        simp [stores] at cell
        exact v.patch_bound (fun n eq => groups n (eq ▸ member)) cell
    · simp at last

/-- In particular the checked little-endian *bytes* have equal length,
and unpacking the patched bytes recovers the new words without truncation. -/
theorem ScalarPayload.packed (ok : ScalarPayload p raw)
    (groups : ∀ n, Row.vector (.init n) ∈ p → n ≤ 16) :
    ∃ before after, HostPacking.pack32 raw = some before ∧
      HostPacking.pack32 (patched p raw) = some after ∧
      before.length = 4 * (offset p p.length + 1) ∧ after.length = before.length ∧
      HostPacking.unpack 4 after raw.length = patched p raw := by
  have pack (ws : List Nat) (small : ∀ w ∈ ws, w < 2^32) :
      HostPacking.pack 4 ws = some (ws.flatMap (le · 4)) :=
    HostPacking.pack_exact.mpr ⟨by decide, small, rfl⟩
  have old := pack raw (NativeWordBounds.words_bound ok.normal ok.emitted)
  have new := pack (patched p raw) (ok.bound groups)
  refine ⟨_, _, old, new, ?_, ?_, ?_⟩
  · rw [HostPacking.pack_length old, ok.size.1]
  · rw [HostPacking.pack_length new, HostPacking.pack_length old, ok.size.2]
  · rw [← ok.size.2]; exact HostPacking.unpack_pack new

/-- Absolute addresses in the ELF and scalar table have a common base.
The signed displacement used by B and J encodings is in *bytes*. -/
theorem byte_displacement (p : List Row) (i j : Nat) :
    4 * ((start (reserve p) (oldPC p j) : Int) - start (reserve p) (oldPC p i)) =
    4 * ((offset p j : Int) - offset p i) := by rw [start_reserve, start_reserve]

/-- `tgt` is the function used by the real scalar lowering. -/
theorem scalar_target {d : Int} (hj : j ≤ p.length)
    (edge : (oldPC p i : Int) + d = oldPC p j) :
    tgt (reserve p) (oldPC p i) d = .ok ((offset p j : Int) - offset p i) := by
  have le := oldPC_le hj
  simp only [tgt, edge, Int.toNat_natCast, start_reserve]
  rw [ite_eq_right (by omega)]

def Edge.native (e : Edge) (displacement : Int) : RInstr :=
  match e with
  | .cond r => .beq (5 + r.val) 0 displacement
  | .jump _ => .j displacement

private theorem native_chunk {chunk : List RInstr} {d : Int}
    (lowered : lowerI (reserve p) (oldPC p i) (e.instr m) = .ok chunk)
    (target : tgt (reserve p) (oldPC p i) (signed e.back m) = .ok d) :
    chunk = [e.native d] := by
  cases e with
  | cond r =>
    obtain ⟨_, _, off, rfl⟩ := lowerI_bz lowered
    cases Except.ok.inj (target.symm.trans off); rfl
  | jump b =>
    obtain ⟨_, off, rfl⟩ := lowerI_jmp lowered
    cases Except.ok.inj (target.symm.trans off); rfl

/-- The patched word is unchanged *and* decodes to the branch with this
expanded displacement. This uses the scalar decoder only on the retained
branch word, never on an RVV replacement. -/
theorem ScalarPayload.branch (ok : ScalarPayload p raw)
    (src : p[i]? = some (.scalar (e.instr m))) (hj : j ≤ p.length)
    (edge : (oldPC p i : Int) + signed e.back m = oldPC p j) :
    (patched p raw)[offset p i]? = raw[offset p i]? ∧
    (patched p raw)[offset p i]? = some (e.native ((offset p j : Int) - offset p i)).encode ∧
    ((patched p raw)[offset p i]?).bind NativeDecode.decode =
      some (e.native ((offset p j : Int) - offset p i)) := by
  have keep : (patched p raw)[offset p i]? = raw[offset p i]? :=
    patched_scalar raw src (k := 0) (by cases e <;> exact Nat.zero_lt_one)
  refine ⟨keep, ?_⟩
  rw [keep]
  obtain ⟨xs, lowered, rfl⟩ := ok.lowered
  obtain ⟨chunk, emit, slot⟩ := lower_slot lowered (reserve_scalar src)
  rw [native_chunk emit (scalar_target hj edge)] at slot
  have first := slot 0 Nat.zero_lt_one
  rw [Nat.add_zero, start_reserve, List.getElem?_cons_zero] at first
  have decode := NativeDecode.lowerA_decode lowered _ (List.mem_iff_getElem?.mpr ⟨_, first⟩)
  rw [List.getElem?_map, first, Option.map_some, Option.bind_some, decode]
  cases e <;> exact ⟨rfl, rfl⟩

/-- Joint statement for the two consumers. The *published* ISA magnitude
and the *decoded* instruction in the patched payload reach one and the same
row, or the terminal ECALL. Neither destination is given as a hypothesis. -/
theorem relocated_control (payload : ScalarPayload p raw) (ok : compact p = some image)
    (src : p[i]? = some (.scalar (e.instr m))) (canonical : e.back = true → 0 < m) :
    ∃ j q, 0 < j ∧ j ≤ p.length ∧ (oldPC p i : Int) + signed e.back m = oldPC p j ∧
      (i : Int) + signed e.back q = j ∧ image[i]? = some (Isa.encode (e.instr q)) ∧
      (patched p raw)[offset p i]? = raw[offset p i]? ∧
      ((patched p raw)[offset p i]?).bind NativeDecode.decode =
        some (e.native ((offset p j : Int) - offset p i)) := by
  obtain ⟨_, j, q, pos, le, old, new, _, row⟩ := compact_control ok src canonical
  obtain ⟨keep, _, decode⟩ := payload.branch src le old
  exact ⟨j, q, pos, le, old, new, row, keep, decode⟩

end FormLang.Simd.Relocation
