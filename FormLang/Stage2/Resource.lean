import FormLang.Stage1.Proof
import FormLang.Stage2.ValidatedProgram

/-! Finite resources for the production text to Form image stage. All addresses
and lengths except source bytes are in Form words, with exclusive ends. -/
namespace FormLang.Stage2.Resource
open Isa Front SelfHost SelfHost.Stage1

def maxText : Nat := 131072
/-- End of the 64 two-MiB regions of the production RV64 data mapping. -/
def memoryEnd : Nat := 0x1000000

def copyBase (s : Stmt) := IN + (ser s).length + OUT + 4 * (compile s).length
def stackBase (s : Stmt) := copyBase s + (ser s).length
def stackEnd (s : Stmt) := stackBase s + 3 * sz s

private theorem lex_length_aux (cs : List Nat) (a : Option Nat) :
    (lexGo cs a).length ≤ cs.length + (if a.isSome then 1 else 0) := by
  induction cs generalizing a with
  | nil => cases a <;> simp [lexGo]
  | cons c cs ih =>
    simp only [lexGo]
    split
    · exact Nat.le_trans (ih _) (by simp)
    · have := ih none
      cases a <;> cases kwOf c <;> simp at this ⊢ <;> omega

theorem lex_length (cs : List Nat) : (lex cs).length ≤ cs.length :=
  lex_length_aux cs none

/-- Both the work potential (including pending jumps) and emitted instruction
count are bounded by *consumed* tokens, even for raw assembly blocks. -/
theorem parseN_bounds (n : Nat) (ts : List Tok) (s : Stmt) (rest : List Tok)
    (h : parseN n ts = some (s, rest)) :
    sz s + rest.length ≤ ts.length ∧ (compile s).length + rest.length ≤ ts.length ∧
    (ser s).length + 5 * rest.length ≤ 5 * ts.length := by
  fun_induction parseN n ts generalizing s rest
  case case2 he i j | case4 he i j =>
    obtain ⟨⟨b,t⟩,hb,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    have := i _ _ he
    have := j _ _ hb
    simp [sz,compile,ser]; omega
  case case6 i =>
    obtain ⟨⟨a,t⟩,ha,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    have := i _ _ ha
    simp [sz,compile,ser]; omega
  case case7 hn _ =>
    obtain ⟨eq,_⟩ := nums_spec _ _ _ _ hn
    cases h
    rw [eq]
    simp [sz,compile,ser,assemble_length]; omega
  all_goals cases h <;> simp [sz,compile,ser,encode_length] <;> omega

theorem parse_bounds {cs : List Nat} {s : Stmt} (hp : parse cs = some s) :
    sz s ≤ cs.length ∧ (compile s).length ≤ cs.length ∧ (ser s).length ≤ 5 * cs.length := by
  unfold parse at hp
  split at hp
  · rename_i a h
    cases hp
    have := parseN_bounds _ _ _ _ h
    have := lex_length cs
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at *
    omega
  · contradiction


/-- Admission checks that do not depend on source spelling or AST depth. -/
def fits (cs : List Nat) (s : Stmt) : Bool :=
  decide (cs.length ≤ maxText) && cs.all (fun c => 0 < c && c < 256) &&
  (ser s).all (fun w => w < 2^64)

structure Layout (cs : List Nat) (s : Stmt) : Prop where
  text : TXT + cs.length < IN
  input : IN + (ser s).length < OUT - 1
  publication : (assemble (compile s)).length ≤ 4 * cs.length
  output : OUT + (assemble (compile s)).length ≤ copyBase s
  scratch : copyBase s + (ser s).length = stackBase s
  highWater : stackEnd s ≤ memoryEnd
  scaling : 0x40000000 + 8 * stackEnd s < 2^64

/-- All disjointness and high-water checks follow from the one text limit.
The front end's speculative padding store has an extra word below OUT-1. -/
theorem layout {cs : List Nat} {s : Stmt} (hp : parse cs = some s)
    (hlen : cs.length ≤ maxText) : Layout cs s := by
  obtain ⟨work,code,input⟩ := parse_bounds hp
  unfold maxText at hlen
  constructor <;> simp only [stackEnd,stackBase,copyBase,TXT,IN,OUT,memoryEnd,assemble_length] <;> omega

private theorem work_length (W : List Item) : W.length ≤ wtW W := by
  induction W with
  | nil => exact Nat.le_refl _
  | cons it W ih =>
    have h : 1 ≤ it.wt := by
      cases it with
      | comp _ s => cases s <;> simp [Item.wt,sz] <;> omega
      | jmp => exact Nat.le_refl _
    rw [List.length_cons,wtW_cons]; omega

/-- The stack cursor and output cursor are those in the stage-1 machine
invariant, not reconstructed from a separate parser or estimated nesting. -/
theorem cursors {ctx : Ctx} {n : Nat} {st : MSt} (h : Inv ctx n st) :
    ctx.SB ≤ st.regs 8 ∧ st.regs 8 ≤ ctx.SB + 3*n ∧
    OUT ≤ st.regs 9 ∧ st.regs 9 ≤ OUT + ctx.tot.length := by
  obtain ⟨W,done,rfl,⟨_,sp,_,_,op,_,_,_,len⟩,_⟩ := h
  have := work_length W
  omega

/-- Prefix decimal accumulation in the machine is computed by three
successive doublings, a sum and a final add. -/
theorem digit_arithmetic {a d : Nat} (h : a * 10 + d < 2^64) :
    a+a < 2^64 ∧ 4*a < 2^64 ∧ 8*a < 2^64 ∧ 8*a+2*a < 2^64 ∧
    8*a+2*a+d < 2^64 := by omega

/-- Any pending accumulator is at most the next completed numeral. -/
theorem lex_acc_bound (cs : List Nat) (a : Nat)
    (h : ∀ v, Tok.num v ∈ lexGo cs (some a) → v < 2^64) : a < 2^64 := by
  induction cs generalizing a with
  | nil => exact h a (by simp [lexGo])
  | cons c cs ih =>
    simp only [lexGo] at h
    split at h
    · have := ih _ h; simp at this; omega
    · exact h a (by simp)

/-- In particular a successful decimal range check on complete tokens
suffices for every digit, including arbitrarily many leading zeros. -/
theorem digit_safe {pre post : List Nat} {c : Nat} {acc : Option Nat}
    (h : ∀ v, Tok.num v ∈ lex (pre ++ c :: post) → v < 2^64)
    (ha : (pre.foldl (fun s c => charStep c s) (none, ⟨0,0,[]⟩)).1 = acc)
    (hd : isDigit c) : acc.getD 0 * 10 + (c-48) < 2^64 := by
  apply lex_acc_bound post
  intro v hv
  apply h
  subst acc
  unfold lex
  suffices aux : ∀ (a : Option Nat) (x : X),
      Tok.num v ∈ lexGo post (some ((pre.foldl (fun s c => charStep c s) (a,x)).1.getD 0 * 10 + (c-48))) →
      Tok.num v ∈ lexGo (pre ++ c :: post) a from aux _ _ hv
  clear hv h
  induction pre with
  | nil => simp [lexGo,hd]
  | cons b bs ih =>
    intro a x hit
    have := ih (charStep b (a,x)).1 (charStep b (a,x)).2 hit
    by_cases hb : isDigit b <;> simp [lexGo,charStep,hb] at this ⊢
    · exact this
    · exact .inr (.inr this)


private def Words (ws : List Nat) : Prop := ∀ w ∈ ws, w < 2^64

@[simp] private theorem words_append (a b : List Nat) : Words (a ++ b) ↔ Words a ∧ Words b := by
  simp only [Words,List.mem_append]
  exact ⟨fun h => ⟨fun w hw => h w (.inl hw), fun w hw => h w (.inr hw)⟩,
    fun h w hw => hw.elim (h.1 w) (h.2 w)⟩

@[simp] private theorem words_cons (a : Nat) (b : List Nat) : Words (a :: b) ↔ a < 2^64 ∧ Words b := by
  simp [Words]

@[simp] private theorem words_nil : Words [] := by simp [Words]

private theorem streamed_words (ts : List Tok) (x : X) (hx : Words x.out)
    (ht : ∀ n, Tok.num n ∈ ts → n < 2^64) : Words (tokRun x ts).out := by
  induction ts generalizing x with
  | nil => exact hx
  | cons t ts ih =>
    apply ih (tokStep x t) _ (fun n hn => ht n (by simp [hn]))
    cases t with
    | kw k =>
      have hk : Words k.tmpl := by cases k <;> simp [Words,Kw.tmpl]
      simp [tokStep,hx,hk]
    | num v =>
      have hv := ht v (by simp)
      have pad : Words (List.replicate x.Z 0) := by simp [Words,List.mem_replicate]
      simp only [tokStep]; split <;> simp [hx,hv,pad]

theorem serialized_words {cs : List Nat} {s : Stmt} (hp : parse cs = some s)
    (hw : Validated.WordsFit cs) : ∀ w ∈ ser s, w < 2^64 := by
  have h := streamed_words (lex cs) ⟨0,0,[]⟩ (by simp [Words]) hw
  rw [lex, ← fin_lex, fin_lex_parse hp] at h
  exact h

/-- No separate AST rejection is needed for parsed, range-checked bytes. -/
theorem fits_of_parse {cs : List Nat} {s : Stmt} (hp : parse cs = some s)
    (hw : Validated.WordsFit cs) (hlen : cs.length ≤ maxText)
    (bytes : ∀ c ∈ cs, 0 < c ∧ c < 256) : fits cs s := by
  simp [fits,hlen,List.all_eq_true]
  exact ⟨bytes, serialized_words hp hw⟩

private theorem offset_nonneg (k : Nat) (d : Int) (h : 0 ≤ d) : 0 ≤ (k : Int) + d := by omega

private theorem compiled_words (s : Stmt) (h : Words (ser s))
    (hlen : (compile s).length ≤ maxText) : Words (assemble (compile s)) := by
  unfold maxText at hlen
  induction s with
  | basic b => simpa [Words,ser,assemble,compile] using h
  | asm D => simp [ser] at h; exact h.2
  | seq a b ia ib =>
    simp [ser] at h
    simp [compile] at hlen
    simpa [assemble,compile] using And.intro (ia h.1 (by omega)) (ib h.2 (by omega))
  | ifz r a b ia ib =>
    simp [ser] at h
    simp [compile] at hlen
    have ha := ia h.2.1 (by omega)
    have hb := ib h.2.2 (by omega)
    simp [assemble,compile,encode,encInt,offset_nonneg] at ha hb ⊢
    exact ⟨h.1, by omega, hb, by omega, ha⟩
  | whilenz r a ia =>
    simp [ser] at h
    simp [compile] at hlen
    have ha := ia h.2 (by omega)
    simp [assemble,compile,encode,encInt,offset_nonneg,
      show ¬ ((compile a).length : Int) + 1 ≤ 0 by omega] at ha ⊢
    exact ⟨h.1, by omega, ha, by omega⟩

/-- Includes all operands, raw assembly fields and generated jump offsets. -/
theorem image_words {cs : List Nat} {s : Stmt} (hp : parse cs = some s)
    (hw : Validated.WordsFit cs) (hlen : cs.length ≤ maxText) :
    ∀ w ∈ assemble (compile s), w < 2^64 :=
  compiled_words s (serialized_words hp hw) (Nat.le_trans (parse_bounds hp).2.1 hlen)

private theorem streamed_length (ts : List Tok) (x : X) : x.out.length ≤ (tokRun x ts).out.length := by
  induction ts generalizing x with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    apply Nat.le_trans _ (ih (tokStep x t))
    cases t with
    | kw => simp [tokStep]
    | num => simp only [tokStep]; split <;> simp <;> omega

/-- Before every frontend iteration the serialized cursor remains below the
output sentinel. Even `numEmit`'s speculative padding store at the exclusive
end fits. The terminator and any increment of the text pointer fit too. -/
theorem frontend_cursors {cs : List Nat} {s : Stmt} (hp : parse cs = some s)
    (hlen : cs.length ≤ maxText) {mt n st} (inv : LoopInv cs mt n st) :
    st.regs 1 + n < IN ∧ IN ≤ st.regs 2 ∧ st.regs 2 ≤ IN + (ser s).length ∧
      st.regs 2 < OUT - 1 := by
  obtain ⟨rest,acc,x,rfl,_,_,limit,_,rep,tail,_⟩ := inv
  rw [fin_lex_parse hp,fin_lex] at tail
  have short := streamed_length (lexGo rest acc) x
  rw [tail] at short
  have := (layout hp hlen).input
  rw [rep.q]
  dsimp only at short
  omega

private theorem pending (ts : List Stmt) : ts.length ≤ (serL ts).length := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    have pos : 0 < (ser t).length := by cases t <;> simp [ser]
    rw [serL_cons,List.length_append,List.length_cons]; omega

/-- The scan reads no farther than the supplied exclusive end. At any
nonempty work forest even the transient increments fit machine words. -/
theorem scan_cursors {m r pe ne k st} (inv : ScanInv m r pe ne k st)
    (hp : pe ≤ memoryEnd) (hn : ne ≤ memoryEnd) :
    st.regs 1 + k = pe ∧ st.regs 2 ≤ ne ∧ st.regs 3 ≤ k ∧
    st.regs 1 + 5 < 2^64 ∧ st.regs 2 + 2 < 2^64 ∧ st.regs 3 + 1 < 2^64 := by
  obtain ⟨ts,rfl,_,count,ptr,len,_⟩ := inv
  have := pending ts
  unfold memoryEnd at hp hn
  omega

/-- An assembly length is multiplied by four only after validating the
payload. Both doublings and the scanner's two pointer advances fit. -/
theorem asm_arithmetic {p : Nat} {D : List Instr}
    (h : p + (ser (.asm D)).length ≤ memoryEnd) :
    2*D.length < 2^64 ∧ 4*D.length < 2^64 ∧ p + 4*D.length + 2 ≤ memoryEnd := by
  simp only [ser,List.length_cons,assemble_length,memoryEnd] at h ⊢
  omega

theorem copy_cursors {m r src dst xs k st} (inv : CopyInv m r src dst xs k st)
    (hs : src + xs.length ≤ memoryEnd) (hd : dst + xs.length ≤ memoryEnd)
    (live : st.regs 3 ≠ 0) :
    src ≤ st.regs 1 ∧ st.regs 1 < memoryEnd ∧ dst ≤ st.regs 9 ∧ st.regs 9 < memoryEnd ∧
    st.regs 3 ≤ memoryEnd := by
  obtain ⟨i,eq,ps,pd,cnt,_⟩ := inv
  omega

end FormLang.Stage2.Resource
