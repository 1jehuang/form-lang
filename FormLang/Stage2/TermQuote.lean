import FormLang.Stage2.TermQuoteEmit

/-!
# The three reflection atoms in `bootstrap/parse.form`

`expand snap` supplies the ordinary word actions for one surface atom.
The source parser accounts for the enclosing action budget. `reserve_expand`
connects that total to every local budget check in the expansion. No
quotation opcode, equality premise or successful typecheck is needed to
recover all input rows from these actions.

The input to this layer is the counted spans after the NUL, not addresses.
The driver is responsible for identifying these spans with the selected
build. Instruction execution, aliasing, the kernel's shared fuel and its
heap are not established here.
-/
namespace FormLang.Stage2.TermQuote
open TermKernel

/-- Image cells are ISA words, source cells are normalized bytes, payload
cells are 32-bit words *after* the ELF prefix, including the final ECALL. -/
structure Snapshot where
  image : List Nat
  source : List Nat
  payload : List Nat
  deriving Repr

/-- `[4999]` is set by any quote. Reaching the payload requires traversing
both preceding spans. A span following the last requested one is ignored. -/
abbrev Ready (snap : Snapshot) (i : Nat) : Prop :=
  i < 3 ∧ ImageOK snap.image ∧ (0 < i → SourceOK snap.source) ∧ (i = 2 → PayloadOK snap.payload)

/-- The public field sequence. For payloads this uses the RV64 backend's
little-endian byte representation, independently of the bit loop. -/
def fields (snap : Snapshot) : Nat → List Nat
  | 0 => snap.image
  | 1 => snap.source
  | 2 => payloadBytes snap.payload
  | _ => []

def width (i : Nat) := if i = 0 then 4 else 1

def rows (snap : Snapshot) (i : Nat) : List (List Nat) :=
  if i = 0 then imageRows snap.image else byteRows (fields snap i)

/-- The expected closed syntax, independent of the generated actions. -/
def quoted (snap : Snapshot) (i : Nat) : Term := foldTerm (width i) (rows snap i)

private def copied (snap : Snapshot) : Nat → List (List Nat)
  | 0 => imageRows snap.image
  | 1 => byteRows snap.source
  | _ => byteRows (snap.payload.flatMap unpackWord)

/-- The parameter for the term source parser. Tags are `@image` (0),
`@source` (1), `@payload` (2), as in `image_token` and `reflect`. -/
def expand (snap : Snapshot) (i : Nat) : Option (List Nat) :=
  if Ready snap i then some (emit (width i) (copied snap i)) else none

variable {snap : Snapshot} {i : Nat} {ws : List Nat}

theorem ready_image : Ready snap 0 ↔ ImageOK snap.image := by simp [Ready]

theorem ready_source : Ready snap 1 ↔ ImageOK snap.image ∧ SourceOK snap.source := by simp [Ready]

theorem ready_payload : Ready snap 2 ↔ ImageOK snap.image ∧ SourceOK snap.source ∧
    PayloadOK snap.payload := by simp [Ready]

theorem width_pos (i : Nat) : 0 < width i := by unfold width; split <;> decide

theorem Ready.fields_ok (ok : Ready snap i) :
    0 < (fields snap i).length ∧ ∀ w ∈ fields snap i, w < 2^64 := by
  match i with
  | 0 => exact ⟨ok.2.1.1, ok.2.1.2.2.2⟩
  | 1 =>
    have src := (ready_source.mp ok).2
    exact ⟨src.1, fun w h => Nat.lt_of_le_of_lt (src.2.2 w h).2 (by decide)⟩
  | 2 =>
    have pay := (ready_payload.mp ok).2.2
    refine ⟨?_, ?_⟩
    · rw [fields, payloadBytes_length]; exact Nat.mul_pos (by decide) pay.1
    · intro w mem
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
      exact Nat.lt_trans b.toNat_lt (by decide)
  | i+3 => exact (Nat.not_lt_of_ge (Nat.le_add_left _ _) ok.1).elim

theorem Ready.rows_exact (ok : Ready snap i) :
    (rows snap i).flatten = fields snap i ∧ ∀ r ∈ rows snap i, r.length = width i := by
  by_cases zero : i = 0
  · subst i; exact imageRows_exact ok.2.1.2.2.1
  · simp only [rows, width, ite_eq_right zero]; exact byteRows_exact _

theorem Ready.nonempty (ok : Ready snap i) : 0 < (rows snap i).length := by
  have h := ok.fields_ok.1
  rw [← ok.rows_exact.1, pc_end ok.rows_exact.2] at h
  exact Nat.pos_of_mul_pos_right h

theorem Ready.fits (ok : Ready snap i) : ∀ w ∈ (rows snap i).flatten, w < 2^64 := by
  rw [ok.rows_exact.1]
  exact ok.fields_ok.2

private theorem Ready.copied_eq (ok : Ready snap i) : copied snap i = rows snap i := by
  match i with
  | 0 | 1 => rfl
  | 2 =>
    change byteRows (snap.payload.flatMap unpackWord) = byteRows (payloadBytes snap.payload)
    rw [payloadBytes_exact (ready_payload.mp ok).2.2.2.2]
  | i+3 => exact (Nat.not_lt_of_ge (Nat.le_add_left _ _) ok.1).elim

/-- Both directions, including the copy guards on earlier spans. -/
theorem expand_emit_iff : expand snap i = some ws ↔
    Ready snap i ∧ ws = emit (width i) (rows snap i) := by
  unfold expand
  split
  · rename_i ok
    rw [ok.copied_eq, Option.some.injEq, and_iff_right ok, eq_comm]
  · simp [*]

theorem expand_iff : expand snap i = some ws ↔ Ready snap i ∧ ws = encode (quoted snap i) := by
  rw [expand_emit_iff]
  refine and_congr_right fun ok => ?_
  rw [emit_eq_encode (width_pos _) ok.rows_exact.2 ok.fits]
  rfl

theorem expand_none_iff : expand snap i = none ↔ ¬ Ready snap i := by
  unfold expand
  split
  · exact iff_of_false (by nofun) (fun bad => bad ‹Ready snap i›)
  · exact iff_of_true rfl ‹¬Ready snap i›

theorem expand_length (ok : expand snap i = some ws) :
    ws.length = 2 * count (width i) (rows snap i) := by
  obtain ⟨valid,rfl⟩ := expand_emit_iff.mp ok
  exact emit_length (width_pos _) valid.rows_exact.2 valid.fits

theorem reserve_expand (ok : expand snap i = some ws) {limit n final : Nat} :
    reserve limit n (width i) (rows snap i) = some final ↔
      final = n + ws.length / 2 ∧ final ≤ limit := by
  obtain ⟨valid,rfl⟩ := expand_emit_iff.mp ok
  exact reserve_iff (width_pos _) valid.rows_exact.2 valid.fits

theorem expand_aligned (ok : expand snap i = some ws) : ws.length % 2 = 0 := by
  rw [(expand_iff.mp ok).2]
  exact encode_aligned _

theorem commits_expand (ok : expand snap i = some ws) (post : List Nat) :
    commits (ws ++ post) = commits post := by
  rw [(expand_iff.mp ok).2]
  exact commits_encode _ _

theorem decode_expand (ok : expand snap i = some ws) : decode ws = some (quoted snap i) := by
  rw [(expand_iff.mp ok).2]
  exact decode_encode _

theorem typing_expand (ok : expand snap i = some ws) :
    Typing [] (quoted snap i) (foldType (width i)) :=
  foldTerm_typing (expand_iff.mp ok).1.rows_exact.2

/-- The expansion may still hit stack or other kernel limits. If its
ordinary actions run, every ambient binder, operand and global is restored
beneath precisely the intended term, even for a quote inside a binder. -/
theorem run_expand (ok : expand snap i = some ws) {fuel : Nat} {s t : State}
    (ran : run fuel s ws = .ok t) : ∃ A, t = s.push ⟨quoted snap i,A⟩ := by
  rw [(expand_iff.mp ok).2] at ran
  exact run_encode (foldTerm_normal _ _) ran

theorem interpret_expand (ok : expand snap i = some ws) (row : List Nat → α → α) (nil : α) :
    (decode ws).bind (interpret row nil) = some ((rows snap i).foldr row nil) := by
  rw [decode_expand ok]
  exact interpret_foldTerm (width i) _ _ _

/-- The fields recovered from wire actions alone. In particular zero
payload bytes and unused ISA fields are retained in their original order. -/
theorem fields_expand (ok : expand snap i = some ws) :
    ((decode ws).bind (interpret List.cons [])).map List.flatten = some (fields snap i) := by
  rw [decode_expand ok, Option.bind_some, quoted, recover_foldTerm, Option.map_some,
    (expand_iff.mp ok).1.rows_exact.1]

/-! ## No two different spans have the same expansion at the same tag -/

/-- The original cells, *before* unpacking any payload word. -/
def Snapshot.span (s : Snapshot) : Nat → List Nat
  | 0 => s.image
  | 1 => s.source
  | 2 => s.payload
  | _ => []

private def packBytes (bs : List Nat) : List Nat :=
  (imageRows bs).map fun four => four.foldr (fun b acc => b + 256*acc) 0

private theorem packBytes_exact (fits : ∀ w ∈ ws, w < 2^32) :
    packBytes (payloadBytes ws) = ws := by
  rw [payloadBytes_exact fits, packBytes]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have ok := fits w (.head _)
    have first : imageRows (unpackWord w ++ ws.flatMap unpackWord) =
        unpackWord w :: imageRows (ws.flatMap unpackWord) := by
      rw [unpackWord_eq ok]
      exact imageRows_cons _ _ _ _ _
    rw [List.flatMap_cons, first, List.map_cons, unpackWord_value ok,
      ih (fun v h => fits v (.tail _ h))]

/-- Projection on valid expansions only. The selector is supplied because
both source and payload have the same byte-fold syntax. -/
def recover (i : Nat) (code : List Nat) : Option (List Nat) :=
  (((decode code).bind (interpret List.cons [])).map List.flatten).map fun bs =>
    if i = 2 then packBytes bs else bs

theorem recover_expand (ok : expand snap i = some ws) :
    recover i ws = some (snap.span i) := by
  rw [recover, fields_expand ok, Option.map_some]
  match i with
  | 0 | 1 | _+3 => rfl
  | 2 =>
    have pay := (ready_payload.mp (expand_iff.mp ok).1).2.2
    exact congrArg some (packBytes_exact pay.2.2)

theorem expand_eq_iff {other : Snapshot} (a : Ready snap i) (b : Ready other i) :
    expand snap i = expand other i ↔ snap.span i = other.span i := by
  have x := expand_iff.mpr (And.intro a rfl)
  have y := expand_iff.mpr (And.intro b rfl)
  constructor
  · intro eq
    have original := recover_expand x
    rw [eq] at x
    exact Option.some.inj (original.symm.trans (recover_expand x))
  · intro eq
    have same : rows snap i = rows other i := by
      match i with
      | 0 => exact congrArg imageRows eq
      | 1 => exact congrArg byteRows eq
      | 2 => exact congrArg byteRows (congrArg payloadBytes eq)
      | _+3 => rfl
    rw [x,y,quoted,quoted,same]

end FormLang.Stage2.TermQuote
