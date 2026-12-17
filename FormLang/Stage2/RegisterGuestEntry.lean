import FormLang.Stage2.RegisterGuestSpan

/-! Execute the keyword literal stores, clear the root of the name trie,
and initialize the common scanner. No preinitialization of the keyword
buffer, node arena, token triples or incoming registers is required. -/
namespace FormLang.Stage2.RegisterGuest.Entry
open SelfHost SelfHost.Stage1 NamedParse

def keywordText : Bytes := registers ++ 32 :: (ifKey ++ 32 :: (gotoKey ++ 32 :: vectors))

structure Ready (xs : Bytes) (s : St) : Prop where
  text : At s.mem 524288 (xs ++ [0])
  keywords : At s.mem 5000 (keywordText ++ [0])
  root : s.mem 5050 = 0
  split : s.mem 524285 = 0
  total : s.mem 524287 = 0
  heap : s.regs R.heap = 2000000
  p : s.regs R.p = 5000
  cursor : s.regs R.cursor = 1500000
  gap : s.regs R.gap = 0
  start : s.regs R.start = 1500012

private def word (n : Nat) : Fin (2^64) := ⟨n % 2^64,Nat.mod_lt _ (by decide)⟩

private def literals (k : Nat) : Bytes → Cursor → Cursor
  | [], q => q
  | x :: xs, q => .scalar (.store (.lit (word k)) (.lit (word x))) :: literals (k+1) xs q

private theorem fill (s : St) (k : Nat) (xs : Bytes) (q : Cursor)
    (room : k + xs.length ≤ 2^64) (small : ∀ c ∈ xs, c < 2^64) :
    ∃ t, Run (literals k xs q) s q t ∧ At t.mem k xs ∧
      ∀ i, i < k ∨ k + xs.length ≤ i → t.mem i = s.mem i := by
  induction xs generalizing s k with
  | nil => exact ⟨s,Run.refl,At_nil _ _,fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨val,tail⟩ := List.forall_mem_cons.mp small
    obtain ⟨t,run,data,same⟩ := ih (store s k x) (k+1) (by omega) tail
    refine ⟨t,Run.store ?_,At_cons.mpr ⟨?_,data⟩,?_⟩
    · change Run _ (store s (word k).val (word x).val) _ _
      rw [show (word k).val = k from Nat.mod_eq_of_lt (by omega),
        show (word x).val = x from Nat.mod_eq_of_lt val]
      exact run
    · rw [same k (.inl (by omega))]
      exact ite_eq_left (Eq.refl k)
    · intro i away
      rw [List.length_cons] at away
      rw [same i (by omega)]
      exact ite_eq_right (show i ≠ k by omega)

private def init (s : St) :=
  let t := store s 5050 0
  let t := setReg t R.heap 2000000
  let t := setReg t R.p 5000
  let t := setReg t R.cursor 1500000
  let t := setReg t R.gap 0
  setReg t R.start 1500012

private theorem initialized (s : St) : Run B.initialize_trie s B.scan (init s) := by
  refine Run.store ?_
  iterate 5 refine Run.assign ?_
  exact Run.label Run.refl

variable {s : St} {xs : Bytes}

theorem keywords (here : At s.mem 524288 (xs ++ [0])) (split : s.mem 524285 = 0)
    (total : s.mem 524287 = 0) : ∃ t, Run B.keywords s B.scan t ∧ Ready xs t := by
  obtain ⟨t,run,data,same⟩ := fill s 5000 (keywordText ++ [0]) B.initialize_trie
    (by decide) (by simp [keywordText,registers,ifKey,gotoKey,vectors])
  have high (i : Nat) (lo : 524285 ≤ i) : (init t).mem i = s.mem i := by
    change Isa.upd t.mem 5050 0 i = _
    rw [Isa.upd,ite_eq_right (by omega)]
    exact same i (.inr (Nat.le_trans (by decide) lo))
  exact ⟨_,run.trans (initialized t),At_frame here (fun i lo _ => high i (by omega)),
    At_upd_out data (.inr (by decide)),rfl,(high _ (by decide)).trans split,
    (high _ (by decide)).trans total,rfl,rfl,rfl,rfl,rfl⟩

/-- Full entry cut, including the two status stores and the NUL after the
source. The first scan is of `registers if goto vectors` at address 5000. -/
theorem beginScan (room : xs.length ≤ 131072) (bytes : ∀ c ∈ xs, 0 < c ∧ c ≤ 127)
    (input : At s.mem 524288 (xs ++ [0])) : ∃ t, Run B.entry s B.scan t ∧ Ready xs t := by
  have data : At (seek s (524288 + xs.length)).mem 524288 (xs ++ [0]) :=
    At_frame input fun i lo _ => seek_mem _ _ i lo
  obtain ⟨t,run,ready⟩ := keywords data rfl rfl
  exact ⟨t,(span input room bytes).trans run,ready⟩

theorem start (valid : Span xs) (input : At s.mem 524288 (xs ++ [0])) :
    ∃ t, Run B.entry s B.scan t ∧ Ready xs t := beginScan valid.2.1 valid.2.2 input

end FormLang.Stage2.RegisterGuest.Entry
