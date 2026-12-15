import FormLang.Stage2.NativeRuntime
import FormLang.Stage2.SafeLink

/-! Safety of record loading and the basic native word encoder. The completed word
    bounds every intermediate shift and addition, since each contribution is nonnegative. -/
namespace FormLang.Stage2.NativeRuntime
open Isa NativeCompiler NativeEncoding SelfHost.Stage1 SafeLink Backend.Rv64

private theorem lrun_brun (a : Stmt) (s : MSt) : lrun a s = brun a s := by
  induction a generalizing s with
  | seq a b ia ib | ifz _ a b ia ib => simp only [lrun, brun, ia, ib]
  | _ => rfl

private theorem run_ok (a : Stmt) (s : MSt) (hf : branching a = true) (ok : OK a s) :
    Run a s (brun a s) := by
  have eq (b : Stmt) : LoopFree b = branching b := by
    induction b with
    | seq a b ia ib | ifz _ a b ia ib => simp only [LoopFree, branching, ia, ib]
    | asm is => cases is <;> rfl
    | _ => rfl
  rw [← lrun_brun]
  exact Run.lf ((eq a).trans hf) ok

theorem read_safe (s : MSt) (room : s.regs 1 + 4 ≤ Resource.memoryEnd)
    (base : 0x1200 ≤ s.regs 1) :
    Run readStmt s (brun readStmt s) := by
  apply run_ok _ _ (by rfl)
  unfold Resource.memoryEnd at room
  simp [readStmt, OK, SafeAt, lrun, execB, Resource.memoryEnd] <;> omega

private theorem straight_seq (a b : Stmt) (s : MSt) (ha : Straight a = true)
    (h : OK a s) (k : OK b (srun a s)) : OK (.seq a b) s := by
  rw [OK, lrun_brun, straight_brun _ ha]
  exact ⟨h,k⟩

theorem double_straight (n : Nat) : Straight (doubleStmt n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [doubleStmt, Straight, ih]

private theorem field_straight (r n b : Nat) : Straight (fieldStmt r n b) = true := by
  simp [fieldStmt, Straight, double_straight]

theorem double_ok (n : Nat) (s : MSt) (h : s.regs 8 * 2^n < 2^64) :
    OK (doubleStmt n) s := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two] at h
    rw [doubleStmt]
    refine straight_seq _ _ _ (double_straight _) (ih (by omega)) ?_
    simpa [OK, SafeAt, double_run] using h

private theorem field_ok (r n b : Nat) (s : MSt) (hr : r ≠ 8)
    (h : s.regs 7 + (s.regs r + b) * 2^n < 2^64) : OK (fieldStmt r n b) s := by
  have hv : s.regs r + b ≤ (s.regs r + b) * 2^n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  unfold fieldStmt
  refine straight_seq _ _ _ rfl True.intro (straight_seq _ _ _ rfl ?_
    (straight_seq _ _ _ (double_straight _) (double_ok _ _ ?_) ?_))
  all_goals simp [OK, SafeAt, srun, execB, double_run, hr] <;> omega

private theorem fields_ok (fs : List Field) (hv : Valid fs) (s : MSt)
    (h : s.regs 7 + value s fs < 2^64) : OK (fieldsStmt fs) s := by
  induction fs generalizing s with
  | nil => exact True.intro
  | cons f fs ih =>
    rcases f with ⟨r,n,b⟩
    have hr := (hv (r,n,b) (by simp)).2
    have ht : Valid fs := fun f hf => hv f (List.mem_cons_of_mem _ hf)
    rw [value, Nat.mul_comm, ← Nat.add_assoc] at h
    rw [fieldsStmt]
    refine straight_seq _ _ _ (field_straight ..) (field_ok _ _ _ _ hr (by omega)) (ih ht _ ?_)
    rw [field_run _ _ _ hr, value_frame _ ht]
    exact h

private theorem straight_safe (a : Stmt) (s : MSt) (ha : Straight a = true) (ok : OK a s) :
    Run a s (srun a s) := by
  rw [← straight_brun _ ha]
  exact run_ok _ _ (straight_branching _ ha) ok

theorem double_safe (n : Nat) (s : MSt) (h : s.regs 8 * 2^n < 2^64) :
    Run (doubleStmt n) s (srun (doubleStmt n) s) :=
  straight_safe _ _ (double_straight _) (double_ok n s h)

theorem emitChunk_ok (c : Chunk) (s : MSt) (hv : Valid c.2)
    (h : c.1 + value s c.2 < 2^64) (room : s.regs 2 < Resource.memoryEnd)
    (base : 0x1200 ≤ s.regs 2) :
    OK (emitChunkStmt c) s := by
  unfold emitChunkStmt
  refine straight_seq _ _ _ (by simp [wordStmt, Straight, fields_straight]) ?_ ?_
  · have hw := word_run c.1 c.2 hv s
    rw [wordStmt, srun, fields_run _ hv] at hw
    exact straight_seq _ _ _ rfl True.intro (fields_ok _ hv _ (hw.symm ▸ h))
  · have hf := word_frame c.1 c.2 2 (by decide) (by decide) s
    unfold Resource.memoryEnd at room
    simp [OK, SafeAt, lrun, execB, hf, Resource.memoryEnd] <;> omega

theorem emitChunk_straight (c : Chunk) : Straight (emitChunkStmt c) = true := by
  simp [emitChunkStmt, wordStmt, Straight, fields_straight]

theorem emitChunk_safe (c : Chunk) (s : MSt) (hv : Valid c.2)
    (h : c.1 + value s c.2 < 2^64) (room : s.regs 2 < Resource.memoryEnd)
    (base : 0x1200 ≤ s.regs 2) :
    Run (emitChunkStmt c) s (srun (emitChunkStmt c) s) :=
  straight_safe _ _ (emitChunk_straight _) (emitChunk_ok c s hv h room base)

theorem emitChunks_ok (cs : List Chunk) (s : MSt) (hs : SafeChunks cs)
    (bound : ∀ w ∈ encoded s cs, w < 2^64) (room : s.regs 2 + cs.length ≤ Resource.memoryEnd)
    (base : 0x1200 ≤ s.regs 2) :
    OK (emitChunksStmt cs) s := by
  induction cs generalizing s with
  | nil => exact True.intro
  | cons c cs ih =>
    have ht := ((safe_cons c cs).mp hs).2
    have hv : Valid c.2 := fun f hf =>
      let hr := hs c (by simp) f hf
      ⟨hr.2.1, hr.2.2.1⟩
    rw [encoded, List.forall_mem_cons] at bound
    rw [List.length_cons] at room
    rw [emitChunksStmt]
    refine straight_seq _ _ _ (emitChunk_straight c)
      (emitChunk_ok c s hv bound.1 (by omega) base) (ih _ ht ?_ ?_ ?_)
    · rw [encoded_frame _ ht]
      exact bound.2
    all_goals rw [emitChunk_cursor]; omega

/-- Safety of the actual dispatch path. Only the space occupied by this opcode's
    expansion is required, with no precondition on scratch registers. -/
theorem dispatch_safe (b : Basic) (hb : Supported (.basic b)) (s : MSt)
    (hr : Ready (.basic b) s) (room : s.regs 2 + (chunks (.basic b)).length ≤ Resource.memoryEnd)
    (base : 0x1200 ≤ s.regs 2) :
    Run dispatchStmt s (brun dispatchStmt s) := by
  apply run_ok _ _ dispatch_branching
  cases b <;> simp only [Supported] at hb
  all_goals try contradiction
  all_goals
    simp only [Ready, encode, List.getElem!_cons_zero, List.getElem!_cons_succ] at hr
    rcases hr with ⟨h3,h4,h5,h6⟩
    simp only [dispatchStmt, boundedStmt, canonicalStmt, threeStmt, twoStmt,
      OK, SafeAt, lrun, execB, upd, h3, h4, h5, h6, ↓reduceIte, Nat.sub_self,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceEqDiff, true_and]
    try simp (disch := omega) only [ite_eq_right]
    apply emitChunks_ok
    · simp only [liChunks, addChunks, subChunks, ldChunks, stChunks, fenceChunks,
        safe_cons, safe_nil, safe_fields_cons, safe_fields_nil]
      decide
    · simp [liChunks, addChunks, subChunks, ldChunks, stChunks, fenceChunks, encoded, value,
        h4, h5, h6] <;> omega
    · exact room
    · exact base

end FormLang.Stage2.NativeRuntime
