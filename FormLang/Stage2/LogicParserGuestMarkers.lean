import FormLang.Stage2.LogicParserGuestScan
import FormLang.Stage2.LogicTacticGuestPrefix

/-! The guest turns LF into an ordinary punctuation store with value zero,
records the address *after* that store in word 5001, then seals the second
stream in `end_text`. These proofs also cover duplicate and missing LF. -/
namespace FormLang.Stage2.LogicParserGuest
open SelfHost SelfHost.Stage1
open Tactics (reset reset_run)

variable {s t u : St} {a b d : Names} {gs ts : List Raw} {n : Nat}

structure Separated (s t : St) (a : Names) : Prop where
  ready : Ready t a
  pc : t.regs R.pc = s.regs R.pc + 1
  tok : t.regs R.tok = s.regs R.tok + 1
  saved : t.mem 5001 = t.regs R.tok
  zero : t.mem (s.regs R.tok) = 0
  frame : ∀ i, 5002 ≤ i → i < s.regs R.tok → t.mem i = s.mem i

private def separate (s : St) :=
  writePunctuation (setReg (store (fetched s) 5001 (s.regs R.tok+1)) R.ch 0)

private theorem separate_mem (s : St) : (separate s).mem =
    Isa.upd (Isa.upd s.mem 5001 (s.regs R.tok+1)) (s.regs R.tok) 0 := rfl

theorem separator (r : Ready s a) (lt : s.regs R.pc < 786432) (lf : s.mem (s.regs R.pc) = 10)
    (first : s.mem 5001 = 0) : ∃ t, Run B.lex s B.lex t ∧ Separated s t a := by
  have prefixRun : Run B.lex s B.lex (separate s) := (dispatch_lf lt lf).trans
    (.no (decide_eq_false (Decidable.not_not.mpr first)) (.store (.assign (.jump (punctuate _)))))
  have lo := r.pc
  have start := r.tok
  have count := r.count
  have space := r.space
  have pc : (separate s).regs R.pc = s.regs R.pc + 1 := rfl
  have tok : (separate s).regs R.tok = s.regs R.tok + 1 := rfl
  have heap : (separate s).regs R.heap = s.regs R.heap := rfl
  have frame : ∀ i, 5002 ≤ i → i < s.regs R.tok → (separate s).mem i = s.mem i := by
    intro i il ih
    rw [separate_mem,Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]
  obtain ⟨f,pool⟩ := r.pool
  refine ⟨_,prefixRun,⟨⟨f,?_⟩,by omega,by omega,by omega,by omega,?_⟩,pc,tok,?_,?_,frame⟩
  · rw [heap,separate_mem]
    exact (pool.store (by decide) (by decide) _).store (by omega) (r.room (by omega)) _
  · rw [frame _ (by decide) (by omega),frame _ (by decide) (by omega)]; exact r.status
  · rw [separate_mem,tok,Isa.upd,ite_eq_right (by omega)]; rfl
  · rw [separate_mem]; exact ite_eq_left rfl

theorem duplicate_lf (r : Ready s a) (lt : s.regs R.pc < 786432) (lf : s.mem (s.regs R.pc) = 10)
    (already : s.mem 5001 ≠ 0) : Failed B.lex s := by
  refine ⟨fetched s,(dispatch_lf lt lf).trans (.yes (decide_eq_true already) .refl),?_,r.status.2⟩
  change s.mem 524286 ≠ 0; rw [r.status.1]; decide

theorem missing_lf (r : Ready s a) (le : s.regs R.pc ≤ 786432) (nul : s.mem (s.regs R.pc) = 0)
    (none : s.mem 5001 = 0) : Failed B.lex s := by
  have lo := r.tok
  have zero : (reset (fetched s)).regs R.tok = 0 := by
    change Isa.upd s.mem (s.regs R.tok) 0 5001 = 0
    rw [Isa.upd,ite_eq_right (by omega),none]
  have pending : Tactics.Pending (reset (fetched s)) := by
    change Isa.upd s.mem (s.regs R.tok) 0 524286 = 1 ∧ Isa.upd s.mem (s.regs R.tok) 0 524287 = 0
    simp only [Isa.upd,ite_eq_right (show 524286 ≠ s.regs R.tok by omega),
      ite_eq_right (show 524287 ≠ s.regs R.tok by omega)]
    exact r.status
  exact (Tactics.missing_separator zero pending).before (dispatch_nul le nul)

structure Between (s : St) (a : Names) (gs : List Raw) : Prop where
  ready : Ready s a
  tok : s.regs R.tok = 2600000 + gs.length + 1
  saved : s.mem 5001 = s.regs R.tok
  goal : At s.mem 2600000 (gs.map (Raw.word a) ++ [0])
  valid : ∀ x ∈ gs, x.Valid a

theorem Separated.tape (sep : Separated t u b) (first : Moved s t a b n gs)
    (start : s.regs R.tok = 2600000) : Between u b gs := by
  have endAt := first.tok.trans (congrArg (· + gs.length) start)
  have data := first.out
  rw [start] at data
  refine ⟨sep.ready,by rw [sep.tok,endAt],sep.saved,?_,first.valid⟩
  rw [At_append,List.length_map,At_cons,← endAt]
  exact ⟨At_frame data (fun i lo hi => sep.frame i (by omega) (by rw [List.length_map] at hi; omega)),
    sep.zero,At_nil _ _⟩

/-- Build both adjacent arrays under the same final dictionary. Only the
last token word is written by reset. The first stream can be empty. -/
theorem Between.seal (between : Between s a gs) (second : Moved s t a b n ts)
    (le : t.regs R.pc ≤ 786432) : Streams (reset (fetched t)) b gs ts := by
  have sep := between.tok
  have last := second.tok
  have start := between.ready.tok
  have bound := second.ready.count
  have room := second.ready.room le
  have same : ∀ i, i < t.regs R.tok → (reset (fetched t)).mem i = t.mem i :=
    fun _ lt => ite_eq_right (Nat.ne_of_lt lt)
  obtain ⟨f,pool⟩ := second.ready.pool
  obtain ⟨valid,eq⟩ := Extends.words second.ext between.valid
  refine ⟨(pool.store (p := t.regs R.tok) (by omega) room 0).dictionary,?_,?_,?_,?_,by omega,
    List.forall_mem_append.mpr ⟨valid,second.valid⟩⟩
  · rw [eq]
    apply At_frame between.goal
    intro i lo hi
    simp only [List.length_append,List.length_map,List.length_singleton] at hi
    rw [same _ (by omega),second.frame _ (by omega) (by omega)]
  · rw [← sep]
    change At (Isa.upd t.mem (t.regs R.tok) 0) _ _
    rw [last,← List.length_map (f := Raw.word b) (as := ts)]
    exact At_snoc second.out 0
  · change (reset (fetched t)).mem 5001 = _
    rw [same _ (by omega),second.frame _ (by decide) (by omega),between.saved,sep]
  · rw [same _ (by omega),same _ (by omega)]; exact second.ready.status

end FormLang.Stage2.LogicParserGuest
