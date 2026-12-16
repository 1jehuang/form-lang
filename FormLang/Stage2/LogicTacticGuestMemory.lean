import FormLang.Stage2.LogicTacticGuestTape

/-! The script buffer begins two words after the relocated frame header.
Only the occupied part of this buffer and the index slots of actually
issued eigenvariables can change. The old trie is not required to have
initialized *internal* nodes outside the lexer dictionary. -/
namespace FormLang.Stage2.LogicParserGuest.Tactics
open LogicSource (Bytes keywordKey encode pack pack_length)
open LogicCheck (Tactic)
open SelfHost SelfHost.Stage1
open Isa (upd)

def position (names : List Bytes) (w : Bytes) := if w ∈ names then names.idxOf w + 1 else 0

theorem position_zero {names : List Bytes} {w : Bytes} :
    position names w = 0 ↔ w ∉ names := by simp [position]

structure Memory (old : St) (addr : Bytes → Nat) (pre : List Tactic) (names : List Bytes)
    (m : Nat → Nat) : Prop where
  dict : Dictionary old.mem addr
  init : Pending old
  bound : pre.length ≤ 8192
  distinct : names.Nodup
  live : ∀ w ∈ names, addr w ≠ 0
  issued : ∀ {w}, addr w ≠ 0 → m (addr w + 4) = position names w
  triples : At m 1048578 (pack pre)
  frame : ∀ i, (i < 1048578 ∨ 1048578 + (pack pre).length ≤ i) →
    (∀ w ∈ names, i ≠ addr w + 4) → m i = old.mem i

variable {old : St} {addr : Bytes → Nat} {pre : List Tactic} {names : List Bytes}
  {m : Nat → Nat} {i tag a b : Nat} {w : Bytes}

theorem Memory.start (d : Dictionary old.mem addr) (init : Pending old) :
    Memory old addr [] [] old.mem :=
  ⟨d, init, by decide, .nil, by simp, fun h => d.index h, At_nil _ _, fun _ _ _ => rfl⟩

theorem Memory.limit (h : Memory old addr pre names m) :
    1048578 + (pack pre).length ≤ 1073154 := by
  have := h.bound
  rw [pack_length]; omega

theorem Memory.low (h : Memory old addr pre names m) (hi : i < 1048578) : m i = old.mem i := by
  apply h.frame i (.inl hi)
  intro w hw
  have := (h.dict.bounds (h.live w hw)).1
  omega

theorem Memory.pending (h : Memory old addr pre names m) : m 524286 = 1 ∧ m 524287 = 0 :=
  ⟨(h.low (by decide)).trans h.init.1, (h.low (by decide)).trans h.init.2⟩

theorem Memory.tokens (h : Memory old addr pre names m) (lo : 2600000 ≤ i) (hi : i < 3000000) :
    m i = old.mem i := by
  have := h.limit
  apply h.frame i (.inr (by omega))
  intro w hw
  have := (h.dict.bounds (h.live w hw)).1
  omega

theorem Memory.key (h : Memory old addr pre names m) (hw : addr w ≠ 0) :
    m (addr w + 3) = keywordKey w := by
  have := h.limit
  have := (h.dict.bounds hw).1
  refine (h.frame _ (.inr (by omega)) ?_).trans (h.dict.key hw)
  intro v hv
  have := h.dict.aligned hw
  have := h.dict.aligned (h.live v hv)
  omega

theorem Memory.root (h : Memory old addr pre names m) (hw : addr w ≠ 0) :
    m (5000000 + addr w) = 0 := by
  have := h.limit
  refine (h.frame _ (.inr (by omega)) ?_).trans (h.dict.root hw)
  intro v hv
  have := (h.dict.bounds (h.live v hv)).2
  omega

/-- The index field lives one word beyond the immutable key. The new
lookup result is `idxOf + 1` on the *new* list of spellings. -/
theorem Memory.insert (h : Memory old addr pre names m) (hw : addr w ≠ 0) (fresh : w ∉ names) :
    Memory old addr pre (names ++ [w]) (upd m (addr w + 4) (names.length + 1)) := by
  refine ⟨h.dict, h.init, h.bound, ?_, ?_, ?_, ?_, ?_⟩
  · simp [List.nodup_append, h.distinct]
    exact fun _ mem eq => fresh (eq ▸ mem)
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h.live _ hv
    · cases List.mem_singleton.mp hv; exact hw
  · intro v hv
    by_cases eq : v = w
    · subst v
      simp [position, List.idxOf_append, fresh]
    have diff : addr v ≠ addr w := mt (h.dict.inj hv hw).mp eq
    rw [upd_apply, ite_eq_right (show addr v + 4 ≠ addr w + 4 by omega), h.issued hv]
    by_cases mem : v ∈ names <;> simp [position, List.idxOf_append, eq, mem]
  · have := h.limit
    have := (h.dict.bounds hw).1
    exact At_upd_out h.triples (.inr (by omega))
  · intro j hj untouched
    rw [upd_apply, ite_eq_right (untouched w (by simp))]
    exact h.frame j hj fun v hv => untouched v (List.mem_append_left _ hv)

/-- All three stores, including unused argument words, in source order. -/
def put3 (m : Nat → Nat) (i tag a b : Nat) := upd (upd (upd m i tag) (i+1) a) (i+2) b

theorem put3_frame {j : Nat} (out : j < i ∨ i + 3 ≤ j) : put3 m i tag a b j = m j := by
  simp (disch := omega) [put3, ite_eq_right]

private theorem put3_at (m : Nat → Nat) (i tag a b : Nat) :
    At (put3 m i tag a b) i [tag, a, b] := by
  simp [put3, At_cons]

private theorem pack_snoc (pre : List Tactic) (t : Tactic) :
    pack (pre ++ [t]) = pack pre ++ encode t := by simp [pack]

theorem Memory.emit (h : Memory old addr pre names m) (room : pre.length < 8192)
    {t : Tactic} (words : [tag, a, b] = encode t) :
    Memory old addr (pre ++ [t]) names (put3 m (1048578 + (pack pre).length) tag a b) := by
  refine ⟨h.dict, h.init, by rw [List.length_append]; exact room, h.distinct, h.live, ?_, ?_, ?_⟩
  · intro v hv
    have := (h.dict.bounds hv).1
    have := h.limit
    exact (put3_frame (.inr (by omega))).trans (h.issued hv)
  · rw [pack_snoc, ← words, At_append]
    exact ⟨At_frame h.triples fun _ _ hi => put3_frame (.inl hi), put3_at _ _ _ _ _⟩
  · intro j hj untouched
    rw [pack_snoc, List.length_append, LogicSource.encode_length] at hj
    rw [put3_frame (by omega)]
    exact h.frame j (by omega) untouched

end FormLang.Stage2.LogicParserGuest.Tactics
