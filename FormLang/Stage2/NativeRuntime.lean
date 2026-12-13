import FormLang.Stage2.NativeProof

/-! Runtime contracts for the emitted native encoder, including its memory writes. -/
set_option linter.deprecated false
namespace FormLang.Stage2.NativeRuntime
open Isa NativeCompiler NativeEncoding SysCodegen

/-- Memory after sequential writes, in increasing word addresses. -/
def writeWords (mem : Nat → Nat) (p : Nat) : List Nat → (Nat → Nat)
  | [] => mem
  | w :: ws => writeWords (upd mem p w) (p + 1) ws

/-- Operands are disjoint from the accumulator, scratch and output-cursor registers. -/
def SafeChunks (cs : List Chunk) : Prop :=
  ∀ c ∈ cs, ∀ f ∈ c.2, f.1 ≠ 2 ∧ f.1 ≠ 7 ∧ f.1 ≠ 8 ∧ f.1 ≠ 9

theorem safe_nil : SafeChunks [] := by intro c hc; cases hc
theorem safe_cons (c : Chunk) (cs : List Chunk) : SafeChunks (c :: cs) ↔
    (∀ f ∈ c.2, f.1 ≠ 2 ∧ f.1 ≠ 7 ∧ f.1 ≠ 8 ∧ f.1 ≠ 9) ∧ SafeChunks cs := by
  constructor
  · intro h; exact ⟨h c (by simp), fun d hd => h d (by simp [hd])⟩
  · rintro ⟨h, ht⟩ d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h
    · exact ht d hd

theorem safe_fields_nil : (∀ f ∈ ([] : List Field),
    f.1 ≠ 2 ∧ f.1 ≠ 7 ∧ f.1 ≠ 8 ∧ f.1 ≠ 9) ↔ True := by
  constructor
  · intro _; trivial
  · intro _ f hf; cases hf
theorem safe_fields_cons (f : Field) (fs : List Field) :
    (∀ g ∈ f :: fs, g.1 ≠ 2 ∧ g.1 ≠ 7 ∧ g.1 ≠ 8 ∧ g.1 ≠ 9) ↔
    (f.1 ≠ 2 ∧ f.1 ≠ 7 ∧ f.1 ≠ 8 ∧ f.1 ≠ 9) ∧
    (∀ g ∈ fs, g.1 ≠ 2 ∧ g.1 ≠ 7 ∧ g.1 ≠ 8 ∧ g.1 ≠ 9) := by
  exact List.forall_mem_cons

def emitChunkStmt (c : Chunk) : Stmt :=
  .seq (wordStmt c.1 c.2)
    (.seq (.basic (.st 2 7)) (.seq (.basic (.li 9 1)) (.basic (.add 2 2 9))))

def emitChunksStmt : List Chunk → Stmt
  | [] => .skip
  | c :: cs => .seq (emitChunkStmt c) (emitChunksStmt cs)

theorem emitChunk_code (c : Chunk) : Emits (emitChunk c) (emitChunkStmt c) :=
  seq_ok (word_code ..) (seq_ok (emit_ok _) (seq_ok (emit_ok _) (emit_ok _)))

theorem emitChunks_code (cs : List Chunk) : Emits (emitChunks cs) (emitChunksStmt cs) := by
  induction cs with
  | nil => exact emit_ok _
  | cons c cs ih => exact seq_ok (emitChunk_code _) ih

theorem emitChunks_gen (cs : List Chunk) (alloc : Nat) :
    Sys.gen (emitChunks cs) alloc = emitChunksStmt cs := emits_gen (emitChunks_code _) _

theorem fields_frame (fs : List Field) (r : Nat) (h7 : r ≠ 7) (h8 : r ≠ 8) (st : MSt) :
    (srun (fieldsStmt fs) st).regs r = st.regs r := by
  induction fs generalizing st with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨src, shift, bias⟩
    simp only [fieldsStmt, srun, ih, field_frame src shift bias r h7 h8]

theorem fields_mem (fs : List Field) (st : MSt) :
    (srun (fieldsStmt fs) st).mem = st.mem := by
  induction fs generalizing st with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨src, shift, bias⟩
    simp only [fieldsStmt, srun, ih, fieldStmt, execB, double_run]

theorem word_frame (base : Nat) (fs : List Field) (r : Nat)
    (h7 : r ≠ 7) (h8 : r ≠ 8) (st : MSt) :
    (srun (wordStmt base fs) st).regs r = st.regs r := by
  simp [wordStmt, srun, fields_frame fs r h7 h8, execB, upd, h7]

theorem word_mem (base : Nat) (fs : List Field) (st : MSt) :
    (srun (wordStmt base fs) st).mem = st.mem := by
  simp [wordStmt, srun, fields_mem, execB]

theorem emitChunk_frame (c : Chunk) (r : Nat)
    (h2 : r ≠ 2) (h7 : r ≠ 7) (h8 : r ≠ 8) (h9 : r ≠ 9) (st : MSt) :
    (srun (emitChunkStmt c) st).regs r = st.regs r := by
  simp [emitChunkStmt, srun, execB, upd, h2, h9, word_frame c.1 c.2 r h7 h8]

theorem emitChunk_cursor (c : Chunk) (st : MSt) :
    (srun (emitChunkStmt c) st).regs 2 = st.regs 2 + 1 := by
  simp [emitChunkStmt, srun, execB, upd, word_frame]

theorem emitChunk_mem (c : Chunk) (hv : Valid c.2) (st : MSt) :
    (srun (emitChunkStmt c) st).mem = upd st.mem (st.regs 2) (c.1 + value st c.2) := by
  simp [emitChunkStmt, srun, execB, word_mem, word_frame, word_run c.1 c.2 hv]

theorem encoded_frame (cs : List Chunk) (hs : SafeChunks cs) (c : Chunk) (st : MSt) :
    encoded (srun (emitChunkStmt c) st) cs = encoded st cs := by
  have hv : ∀ fs, (∀ f ∈ fs, f.1 ≠ 2 ∧ f.1 ≠ 7 ∧ f.1 ≠ 8 ∧ f.1 ≠ 9) →
      value (srun (emitChunkStmt c) st) fs = value st fs := by
    intro fs hf
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      rcases f with ⟨r, shift, bias⟩
      have hr := hf (r, shift, bias) (by simp)
      simp only [value, emitChunk_frame c r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2,
        ih (fun f h => hf f (List.mem_cons_of_mem _ h))]
  induction cs with
  | nil => rfl
  | cons d cs ih =>
    simp only [encoded, hv d.2 (hs d (by simp)),
      ih (fun c h => hs c (List.mem_cons_of_mem _ h))]

/-- General output contract. Neither operands nor chunk-list length are enumerated. -/
theorem emitChunks_run (cs : List Chunk) (hs : SafeChunks cs) (st : MSt) :
    let out := srun (emitChunksStmt cs) st
    out.mem = writeWords st.mem (st.regs 2) (encoded st cs) ∧
    out.regs 2 = st.regs 2 + cs.length ∧
    ∀ r, r ≠ 2 → r ≠ 7 → r ≠ 8 → r ≠ 9 → out.regs r = st.regs r := by
  induction cs generalizing st with
  | nil => simp [emitChunksStmt, srun, encoded, writeWords]
  | cons c cs ih =>
    have ht : SafeChunks cs := fun c h => hs c (List.mem_cons_of_mem _ h)
    have hc : Valid c.2 := fun f h => ⟨(hs c (by simp) f h).2.1, (hs c (by simp) f h).2.2.1⟩
    have hh := ih ht (srun (emitChunkStmt c) st)
    simp only [emitChunksStmt, srun] at hh ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [hh.1, encoded_frame cs ht, emitChunk_mem c hc, emitChunk_cursor]
      rfl
    · rw [hh.2.1, emitChunk_cursor]
      simp [Nat.add_assoc, Nat.add_comm]
    · intro r h2 h7 h8 h9
      rw [hh.2.2 r h2 h7 h8 h9, emitChunk_frame c r h2 h7 h8 h9]

theorem emitChunks_straight (cs : List Chunk) : Straight (emitChunksStmt cs) = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [emitChunksStmt, emitChunkStmt, wordStmt, Straight, fields_straight, ih]

/-- The actual Sys-generated chunk emitter executes on the Form ISA. -/
theorem emitChunks_exec (cs : List Chunk) (st : MSt) :
    Steps (compile (Sys.gen (emitChunks cs))) 0 st
      (compile (Sys.gen (emitChunks cs))).length
      (srun (emitChunksStmt cs) st) (scost (emitChunksStmt cs)) := by
  rw [emitChunks_gen]
  exact compile_run (straight_eval _ (emitChunks_straight _) st)

/-- A total evaluator for loop-free control flow. Its result is justified below. -/
def branching : Stmt → Bool
  | .basic _ | .asm [] => true
  | .seq a b | .ifz _ a b => branching a && branching b
  | _ => false

def brun : Stmt → MSt → MSt
  | .basic b, st => execB b st
  | .seq a b, st => brun b (brun a st)
  | .ifz r a b, st => if st.regs r = 0 then brun a st else brun b st
  | _, st => st

def bcostRun : Stmt → MSt → Cost Res
  | .basic b, _ => bcost b
  | .seq a b, st => bcostRun a st + bcostRun b (brun a st)
  | .ifz r a b, st => if st.regs r = 0 then brC + bcostRun a st else brC + bcostRun b st + brC
  | _, _ => 0

theorem brun_eval (s : Stmt) (hs : branching s = true) (st : MSt) :
    Eval s st (brun s st) (bcostRun s st) := by
  induction s generalizing st with
  | basic b => exact .basic
  | seq a b ia ib =>
    simp only [branching, Bool.and_eq_true] at hs
    exact .seq (ia hs.1 st) (ib hs.2 _)
  | ifz r a b ia ib =>
    simp only [branching, Bool.and_eq_true] at hs
    simp only [brun, bcostRun]
    split
    · exact .ifz_z ‹_› (ia hs.1 st)
    · exact .ifz_nz ‹_› (ib hs.2 st)
  | whilenz => simp [branching] at hs
  | asm is => cases is with
    | nil => exact eval_skip st
    | cons => simp [branching] at hs

theorem straight_brun (s : Stmt) (hs : Straight s = true) (st : MSt) :
    brun s st = srun s st := by
  induction s generalizing st with
  | basic => rfl
  | seq a b ia ib =>
    simp only [Straight, Bool.and_eq_true] at hs
    simp only [brun, srun, ia hs.1, ib hs.2]
  | ifz => simp [Straight] at hs
  | whilenz => simp [Straight] at hs
  | asm is => cases is <;> rfl

theorem straight_branching (s : Stmt) (hs : Straight s = true) : branching s = true := by
  induction s with
  | basic => rfl
  | seq a b ia ib =>
    simp only [Straight, Bool.and_eq_true] at hs
    simp [branching, ia hs.1, ib hs.2]
  | ifz => simp [Straight] at hs
  | whilenz => simp [Straight] at hs
  | asm is => cases is with
    | nil => rfl
    | cons => simp [Straight] at hs

@[simp] theorem brun_chunks (cs : List Chunk) (st : MSt) :
    brun (emitChunksStmt cs) st = srun (emitChunksStmt cs) st :=
  straight_brun _ (emitChunks_straight _) _

def rejectStmt : Stmt := .seq (.basic (.li 12 1)) (.basic (.li 10 0))
def boundedStmt (r limit : Nat) (yes : Stmt) : Stmt :=
  .seq (.basic (.li 9 (limit+1)))
    (.seq (.basic (.sub 8 9 r)) (.ifz 8 rejectStmt yes))
def canonicalStmt (r : Nat) (yes : Stmt) : Stmt := .ifz r yes rejectStmt

def threeStmt (cs : List Chunk) : Stmt :=
  boundedStmt 4 26 (boundedStmt 5 26 (boundedStmt 6 26 (emitChunksStmt cs)))
def twoStmt (cs : List Chunk) : Stmt :=
  boundedStmt 4 26 (boundedStmt 5 26 (canonicalStmt 6 (emitChunksStmt cs)))

theorem reject_code : Emits reject rejectStmt := seq_ok (emit_ok _) (emit_ok _)
theorem bounded_code (r limit : Nat) {yes : Sys.Sys Unit} {s : Stmt} (h : Emits yes s) :
    Emits (bounded r limit yes) (boundedStmt r limit s) :=
  seq_ok (emit_ok _) (seq_ok (emit_ok _) (branch_ok _ reject_code h))
theorem canonical_code (r : Nat) {yes : Sys.Sys Unit} {s : Stmt} (h : Emits yes s) :
    Emits (canonical r yes) (canonicalStmt r s) := branch_ok _ h reject_code
theorem three_code (cs : List Chunk) : Emits (threeRegs cs) (threeStmt cs) :=
  bounded_code _ _ (bounded_code _ _ (bounded_code _ _ (emitChunks_code _)))
theorem two_code (cs : List Chunk) : Emits (twoRegs cs) (twoStmt cs) :=
  bounded_code _ _ (bounded_code _ _ (canonical_code _ (emitChunks_code _)))

def dispatchStmt : Stmt :=
  .ifz 3 (boundedStmt 4 26 (boundedStmt 5 2047 (canonicalStmt 6 (emitChunksStmt liChunks))))
    (.seq (.basic (.li 9 1)) (.seq (.basic (.sub 3 3 9))
     (.ifz 3 (threeStmt addChunks)
      (.seq (.basic (.sub 3 3 9)) (.ifz 3 (threeStmt subChunks)
       (.seq (.basic (.sub 3 3 9)) (.ifz 3 (twoStmt ldChunks)
        (.seq (.basic (.sub 3 3 9)) (.ifz 3 (twoStmt stChunks)
         (.seq (.basic (.sub 3 3 9)) (.ifz 3
          (canonicalStmt 4 (canonicalStmt 5 (canonicalStmt 6 (emitChunksStmt fenceChunks)))) rejectStmt)))))))))))

theorem dispatch_code : Emits dispatch dispatchStmt :=
  branch_ok _ (bounded_code _ _ (bounded_code _ _ (canonical_code _ (emitChunks_code _))))
    (seq_ok (emit_ok _) (seq_ok (emit_ok _)
     (branch_ok _ (three_code _)
      (seq_ok (emit_ok _) (branch_ok _ (three_code _)
       (seq_ok (emit_ok _) (branch_ok _ (two_code _)
        (seq_ok (emit_ok _) (branch_ok _ (two_code _)
         (seq_ok (emit_ok _) (branch_ok _
          (canonical_code _ (canonical_code _ (canonical_code _ (emitChunks_code _)))) reject_code)))))))))))

theorem dispatch_branching : branching dispatchStmt = true := by
  simp [dispatchStmt, boundedStmt, canonicalStmt, rejectStmt, threeStmt, twoStmt, branching,
    straight_branching _ (emitChunks_straight _)]

theorem chunks_mem (cs : List Chunk) (hs : SafeChunks cs) (st : MSt) :
    (srun (emitChunksStmt cs) st).mem = writeWords st.mem (st.regs 2) (encoded st cs) :=
  (emitChunks_run cs hs st).1
theorem chunks_cursor (cs : List Chunk) (hs : SafeChunks cs) (st : MSt) :
    (srun (emitChunksStmt cs) st).regs 2 = st.regs 2 + cs.length :=
  (emitChunks_run cs hs st).2.1
theorem chunks_frame (cs : List Chunk) (hs : SafeChunks cs) (st : MSt) (r : Nat)
    (h2 : r ≠ 2) (h7 : r ≠ 7) (h8 : r ≠ 8) (h9 : r ≠ 9) :
    (srun (emitChunksStmt cs) st).regs r = st.regs r :=
  (emitChunks_run cs hs st).2.2 r h2 h7 h8 h9

def Ready (i : Instr) (st : MSt) : Prop :=
  st.regs 3 = (encode i)[0]! ∧ st.regs 4 = (encode i)[1]! ∧
  st.regs 5 = (encode i)[2]! ∧ st.regs 6 = (encode i)[3]!

/-- Dispatch consumes the serialized opcode, validates all operands, writes precisely
the expected native words and preserves the input cursor, count and success status. -/
theorem dispatch_run (b : Basic) (hb : Supported (.basic b)) (st : MSt)
    (hr : Ready (.basic b) st) :
    let out := brun dispatchStmt st
    out.mem = writeWords st.mem (st.regs 2) (encoded (operands (.basic b)) (chunks (.basic b))) ∧
    out.regs 2 = st.regs 2 + (chunks (.basic b)).length ∧
    out.regs 1 = st.regs 1 ∧ out.regs 10 = st.regs 10 ∧ out.regs 12 = st.regs 12 := by
  have hl : SafeChunks liChunks := by
    simp only [liChunks, safe_cons, safe_nil, safe_fields_cons, safe_fields_nil]; decide
  have ha : SafeChunks addChunks := by
    simp only [addChunks, safe_cons, safe_nil, safe_fields_cons, safe_fields_nil]; decide
  have hs : SafeChunks subChunks := by
    simp only [subChunks, safe_cons, safe_nil, safe_fields_cons, safe_fields_nil]; decide
  have hd : SafeChunks ldChunks := by
    simp only [ldChunks, safe_cons, safe_nil, safe_fields_cons, safe_fields_nil]; decide
  have ht : SafeChunks stChunks := by
    simp only [stChunks, safe_cons, safe_nil, safe_fields_cons, safe_fields_nil]; decide
  have hf : SafeChunks fenceChunks := by
    simp only [fenceChunks, safe_cons, safe_nil, safe_fields_nil]; decide
  cases b <;> simp only [Supported] at hb
  all_goals try contradiction
  all_goals
    simp only [Ready, encode, List.getElem!_cons_zero, List.getElem!_cons_succ] at hr
    rcases hr with ⟨h3, h4, h5, h6⟩
    simp only [dispatchStmt, boundedStmt, canonicalStmt, threeStmt, twoStmt,
      brun, brun_chunks, execB, upd, h3, h4, h5, h6, ↓reduceIte,
      Nat.sub_self, Nat.reduceSub, Nat.reduceAdd, Nat.reduceEqDiff]
    try simp (disch := omega) only [if_neg]
    all_goals
      simp (disch := first | assumption | decide) only [chunks_mem, chunks_cursor, chunks_frame]
      simp [chunks, encoded, value, operands, encode, upd, h4, h5, h6,
        liChunks, addChunks, subChunks, ldChunks, stChunks, fenceChunks]

def readStmt : Stmt :=
  .seq (.basic (.li 9 1))
    (.seq (.basic (.ld 3 1)) (.seq (.basic (.add 1 1 9))
     (.seq (.basic (.ld 4 1)) (.seq (.basic (.add 1 1 9))
      (.seq (.basic (.ld 5 1)) (.seq (.basic (.add 1 1 9))
       (.seq (.basic (.ld 6 1)) (.basic (.add 1 1 9)))))))))

theorem read_code : Emits readRecord readStmt :=
  seq_ok (emit_ok _) (seq_ok (emit_ok _) (seq_ok (emit_ok _)
   (seq_ok (emit_ok _) (seq_ok (emit_ok _) (seq_ok (emit_ok _)
    (seq_ok (emit_ok _) (seq_ok (emit_ok _) (emit_ok _))))))))

def HasRecord (i : Instr) (mem : Nat → Nat) (p : Nat) : Prop :=
  mem p = (encode i)[0]! ∧ mem (p+1) = (encode i)[1]! ∧
  mem (p+2) = (encode i)[2]! ∧ mem (p+3) = (encode i)[3]!

theorem read_run (i : Instr) (st : MSt) (h : HasRecord i st.mem (st.regs 1)) :
    let out := brun readStmt st
    Ready i out ∧ out.mem = st.mem ∧ out.regs 1 = st.regs 1 + 4 ∧
    out.regs 2 = st.regs 2 ∧ out.regs 10 = st.regs 10 ∧ out.regs 12 = st.regs 12 := by
  exact ⟨h, rfl, rfl, rfl, rfl, rfl⟩

def recordStmt : Stmt := .seq readStmt dispatchStmt

theorem record_code : Emits (thenBlock readRecord dispatch) recordStmt :=
  seq_ok read_code dispatch_code

theorem record_branching : branching recordStmt = true := by
  simp [recordStmt, readStmt, branching, dispatch_branching]

/-- A complete record is read from memory and dynamically dispatched. The theorem
holds for every supported operand tuple and every surrounding machine state. -/
theorem record_run (b : Basic) (hb : Supported (.basic b)) (st : MSt)
    (hi : HasRecord (.basic b) st.mem (st.regs 1)) :
    let out := brun recordStmt st
    out.mem = writeWords st.mem (st.regs 2) (encoded (operands (.basic b)) (chunks (.basic b))) ∧
    out.regs 2 = st.regs 2 + (chunks (.basic b)).length ∧
    out.regs 1 = st.regs 1 + 4 ∧ out.regs 10 = st.regs 10 ∧ out.regs 12 = st.regs 12 := by
  have hr := read_run (.basic b) st hi
  have hd := dispatch_run b hb (brun readStmt st) hr.1
  simpa only [recordStmt, brun, hr.2.1, hr.2.2.1, hr.2.2.2.1,
    hr.2.2.2.2.1, hr.2.2.2.2.2] using hd

theorem record_exec (b : Basic) (hb : Supported (.basic b)) (st : MSt)
    (hi : HasRecord (.basic b) st.mem (st.regs 1)) :
    ∃ out c,
      Steps (compile (Sys.gen (thenBlock readRecord dispatch))) 0 st
        (compile (Sys.gen (thenBlock readRecord dispatch))).length out c ∧
      out.mem = writeWords st.mem (st.regs 2) (encoded (operands (.basic b)) (chunks (.basic b))) ∧
      out.regs 2 = st.regs 2 + (chunks (.basic b)).length ∧
      out.regs 1 = st.regs 1 + 4 ∧ out.regs 10 = st.regs 10 ∧ out.regs 12 = st.regs 12 := by
  refine ⟨brun recordStmt st, bcostRun recordStmt st, ?_, record_run b hb st hi⟩
  rw [emits_gen record_code]
  exact compile_run (brun_eval _ record_branching st)

theorem encoded_length (st : MSt) (cs : List Chunk) : (encoded st cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [encoded, ih]

def nativeWords (bs : List Basic) : List Nat :=
  bs.flatMap fun b => encoded (operands (.basic b)) (chunks (.basic b))

def Input : List Basic → (Nat → Nat) → Nat → Prop
  | [], _, _ => True
  | b :: bs, mem, p => HasRecord (.basic b) mem p ∧ Input bs mem (p+4)

/-- Either ordering of two nonoverlapping word-addressed regions is allowed. -/
def Apart (p n q m : Nat) : Prop := p + n ≤ q ∨ q + m ≤ p

theorem writeWords_frame (mem : Nat → Nat) (p : Nat) (ws : List Nat) (a : Nat)
    (ha : a < p ∨ p + ws.length ≤ a) : writeWords mem p ws a = mem a := by
  induction ws generalizing mem p with
  | nil => rfl
  | cons w ws ih =>
    simp only [writeWords]
    rw [ih (upd mem p w) (p+1) (by simp only [List.length_cons] at ha; omega)]
    simp only [upd]
    split
    · simp only [List.length_cons] at ha; omega
    · rfl

theorem writeWords_append (mem : Nat → Nat) (p : Nat) (xs ys : List Nat) :
    writeWords mem p (xs ++ ys) = writeWords (writeWords mem p xs) (p + xs.length) ys := by
  induction xs generalizing mem p with
  | nil => simp [writeWords]
  | cons x xs ih =>
    simp only [List.cons_append, writeWords, ih, List.length_cons]
    congr 1 <;> omega

theorem input_congr (bs : List Basic) (mem mem' : Nat → Nat) (p : Nat)
    (hi : Input bs mem p)
    (he : ∀ k, k < 4 * bs.length → mem' (p+k) = mem (p+k)) : Input bs mem' p := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rcases hi with ⟨hr, ht⟩
    constructor
    · have eq (k : Nat) (hk : k < 4) : mem' (p+k) = mem (p+k) :=
        he k (by simp only [List.length_cons]; omega)
      exact ⟨(eq 0 (by decide)).trans hr.1, (eq 1 (by decide)).trans hr.2.1,
        (eq 2 (by decide)).trans hr.2.2.1, (eq 3 (by decide)).trans hr.2.2.2⟩
    · apply ih (p+4) ht
      intro k hk
      have h := he (4+k) (by simp only [List.length_cons]; omega)
      simpa only [Nat.add_assoc] using h

theorem input_write (bs : List Basic) (mem : Nat → Nat) (p q : Nat) (ws : List Nat)
    (hi : Input bs mem p) (ha : Apart p (4 * bs.length) q ws.length) :
    Input bs (writeWords mem q ws) p := by
  apply input_congr bs mem _ p hi
  intro k hk
  apply writeWords_frame
  rcases ha with ha | ha <;> omega

def decStmt : Stmt := .seq (.basic (.li 9 1)) (.basic (.sub 10 10 9))
def bodyStmt : Stmt := .seq readStmt (.seq dispatchStmt decStmt)
def codegenStmt : Stmt := .seq (.basic (.li 12 0))
  (.seq (.whilenz 10 bodyStmt) (.ifz 12 (emitChunksStmt [(0x73, [])]) .skip))

theorem codegen_code : Emits NativeCompiler.codegen codegenStmt := by
  unfold NativeCompiler.codegen codegenStmt bodyStmt decStmt
  exact seq_ok (emit_ok _)
    (seq_ok (loop_ok _ (seq_ok read_code (seq_ok dispatch_code (seq_ok (emit_ok _) (emit_ok _)))))
      (branch_ok _ (emitChunks_code _) (emit_ok _)))

theorem body_branching : branching bodyStmt = true := by
  simp [bodyStmt, decStmt, branching, dispatch_branching, readStmt]

theorem body_run (b : Basic) (hb : Supported (.basic b)) (st : MSt)
    (hi : HasRecord (.basic b) st.mem (st.regs 1)) :
    let out := brun bodyStmt st
    out.mem = writeWords st.mem (st.regs 2) (encoded (operands (.basic b)) (chunks (.basic b))) ∧
    out.regs 2 = st.regs 2 + (chunks (.basic b)).length ∧
    out.regs 1 = st.regs 1 + 4 ∧ out.regs 10 = st.regs 10 - 1 ∧ out.regs 12 = st.regs 12 := by
  have h := record_run b hb st hi
  simp only [bodyStmt, recordStmt, brun] at h ⊢
  generalize brun dispatchStmt (brun readStmt st) = out at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, congrArg (fun n => n-1) h.2.2.2.1, h.2.2.2.2⟩

end FormLang.Stage2.NativeRuntime
