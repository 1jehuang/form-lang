import FormLang.Sys.ByteMem

/-!
Serialized single-byte calls. Trusted ingress selects the specialized Job and
protected arena (x86 GP), never supplied by the guest. Each 34-word row holds
reservation (zero disables), free credit and 256 packed bytes. Provision with
free + reserved < 2^64, map without wrap, clear payload before reassignment.
r0 = read (0) or write (1), r1 = offset, r2 = write byte (ignored on read).
r16 = 0 on failure, otherwise 1 + transferred byte. Private scratch r16..21.
Malformed calls release the entire reservation and disable further calls.
-/
namespace FormLang.Sys.KBuffer
open Isa

abbrev Job := Fin 65536
def row (j : Job) := 34 * j.val
def base (j : Job) := 8 * (row j + 2)
def Own (j : Job) (w : Nat) := row j ≤ w ∧ w < row j + 34

theorem disjoint {j k : Job} (h : j ≠ k) {w} (a : Own j w) : ¬ Own k w := by
  have : j.val ≠ k.val := fun e => h (Fin.ext e)
  unfold Own row at a ⊢
  omega

theorem bounded (j : Job) {i : Nat} (hi : i < 256) :
    Own j ((base j + i) / 8) ∧ row j + 2 ≤ (base j + i) / 8 ∧
    base j + i < 65536 * 272 := by
  unfold Own base row
  omega

private def attempt (j : Job) : Stmt :=
  .seq (.basic (.li 19 256)) <|
  .seq (.basic (.sub 20 19 1)) <|
  .ifz 20 (.asm []) <|
  .seq (.basic (.li 21 (base j))) <|
  .seq (.basic (.add 21 21 1)) <|
  .seq (.basic (.li 20 1)) <|
  .ifz 0 (.seq (.basic (.ldw .b1 16 21)) (.basic (.add 16 16 20))) <|
  .seq (.basic (.sub 18 0 20)) <|
  .ifz 18
    (.seq (.basic (.sub 19 19 2)) <|
     .ifz 19 (.asm []) (.seq (.basic (.stw .b1 21 2)) (.basic (.add 16 2 20))))
    (.asm [])

private def refund (j : Job) : Stmt :=
  .seq (.basic (.li 19 (row j + 1))) <|
  .seq (.basic (.ld 20 19)) <|
  .seq (.basic (.ld 18 17)) <|
  .seq (.basic (.add 20 20 18)) <|
  .seq (.basic (.st 19 20)) (.basic (.st 17 16))

/-- Statement witness for `scripts/kbuffer/Buffer.form.in`. The result is in r16. -/
def syscall (j : Job) : Stmt :=
  .seq (.basic (.li 16 0)) <|
  .seq (.basic (.li 17 (row j))) <|
  .seq (.basic (.ld 18 17)) <|
  .ifz 18 (.asm []) <|
  .seq (attempt j) (.ifz 16 (refund j) (.asm []))

abbrev Mem := Nat → Nat

def write (m : Mem) (x v : Nat) := upd m (x/8) (putB (m (x/8)) (x%8) 1 v)
def release (j : Job) (m : Mem) :=
  upd (upd m (row j + 1) (m (row j + 1) + m (row j))) (row j) 0

def spec (j : Job) (s : MSt) : Nat × Mem :=
  let x := base j + s.regs 1
  if s.mem (row j) = 0 then (0,s.mem)
  else if s.regs 1 ≥ 256 then (0,release j s.mem)
  else if s.regs 0 = 0 then (getB (s.mem (x/8)) (x%8) 1 + 1,s.mem)
  else if s.regs 0 = 1 ∧ s.regs 2 < 256 then (s.regs 2 + 1,write s.mem x (s.regs 2))
  else (0,release j s.mem)

theorem refines (j : Job) (s : MSt) :
    ∃ t c, Eval (syscall j) s t c ∧ (t.regs 16,t.mem) = spec j s := by
  -- Follow the control flow of the specification. In the final rejection
  -- case the opcode may be wrong, or a write may carry an oversized byte.
  simp only [spec,ge_iff_le,← Nat.sub_eq_zero_iff_le]
  repeat' split
  case' isFalse => by_cases op : s.regs 0 - 1 = 0
  all_goals
    apply Exists.intro
    apply Exists.intro
    apply And.intro
    · repeat' first
        | apply Eval.seq
        | exact Eval.basic
        | exact eval_skip _
        | apply Eval.ifz_z
          first
            | rfl
            | assumption
            | change s.regs 0 - 1 = 0; omega
            | change 256 - s.regs 2 = 0; omega
        | apply Eval.ifz_nz
          first | assumption | exact Nat.succ_ne_zero _ | change 256 - s.regs 2 ≠ 0; omega
    rfl

abbrev code (j : Job) := compile (syscall j)

theorem terminates (j : Job) (s : MSt) :
    ∃ t c, Steps (code j) 0 s (code j).length t c := by
  obtain ⟨t,c,e,_⟩ := refines j s
  exact ⟨t,c,compile_run e⟩

theorem contract {j s t c} (run : Steps (code j) 0 s (code j).length t c) :
    (t.regs 16,t.mem) = spec j s := by
  obtain ⟨u,d,e,h⟩ := refines j s
  obtain ⟨rfl,rfl⟩ := machine_eq_source e run
  exact h

theorem separation {j k s t c} (run : Steps (code j) 0 s (code j).length t c)
    (ne : j ≠ k) {w} (peer : Own k w) : t.mem w = s.mem w := by
  have out := congrArg Prod.snd (contract run)
  change t.mem = _ at out
  have h := disjoint (Ne.symm ne) peer
  have a : w ≠ row j := by unfold Own at h; omega
  have b : w ≠ row j + 1 := by unfold Own at h; omega
  rw [out]
  by_cases hi : s.regs 1 ≥ 256
  · simp only [spec,hi,ite_true]; split <;> simp [release,upd,a,b]
  have d : w ≠ (base j + s.regs 1)/8 := by
    intro e; rw [e] at h; exact h (bounded j (by omega)).1
  simp only [spec,ite_eq_right hi]
  repeat' split
  all_goals simp [release,write,upd,a,b,d]

theorem disabled {j s t c} (run : Steps (code j) 0 s (code j).length t c)
    (off : s.mem (row j) = 0) : t.regs 16 = 0 ∧ t.mem = s.mem := by
  simpa [spec,off] using contract run

theorem refund_disable {j s t c} (run : Steps (code j) 0 s (code j).length t c)
    (bad : s.regs 1 ≥ 256 ∨ s.regs 0 > 1 ∨ (s.regs 0 = 1 ∧ s.regs 2 ≥ 256)) :
    t.regs 16 = 0 ∧ t.mem (row j) = 0 ∧
    t.mem (row j + 1) = s.mem (row j + 1) + s.mem (row j) ∧
    ∀ w, w ≠ row j → w ≠ row j + 1 → t.mem w = s.mem w := by
  have h := contract run
  by_cases off : s.mem (row j) = 0
  · obtain ⟨r,m⟩ := disabled run off
    simp [r,m,off]
  have e : spec j s = (0,release j s.mem) := by
    unfold spec
    repeat' first | rfl | split | omega
  rw [e,Prod.mk.injEq] at h
  simp [h.1,h.2,release,upd]
  intros; split <;> first | rfl | contradiction

/-- The word update implements exactly a single byte update, including
preservation of neighboring bytes within the same word. -/
theorem packed (m : Mem) (x v : Nat) (hv : v < 256) :
    write (ByteMem.wordView m) x v = ByteMem.wordView (upd m x v) := by
  funext w
  have e : ByteMem.wrLE SW.b1.bytes m x v = upd m x v := by
    change upd m x (v % 256) = _
    rw [Nat.mod_eq_of_lt hv]
  rw [← e]
  unfold write ByteMem.wordView upd
  rw [ByteMem.rdLE_wrLE_sub .b1 m x v w (by change x % 1 = 0; omega)]
  split
  · subst w; rfl
  · rfl

theorem read_byte {j s t c m} (run : Steps (code j) 0 s (code j).length t c)
    (view : s.mem = ByteMem.wordView m) (wf : ByteMem.WF m)
    (on : s.mem (row j) ≠ 0) (op : s.regs 0 = 0) (hi : s.regs 1 < 256) :
    t.regs 16 = m (base j + s.regs 1) + 1 ∧ t.mem = s.mem := by
  have h := contract run
  simp only [spec,ite_eq_right on,ite_eq_right (Nat.not_le.mpr hi),op,ite_true,
    Prod.mk.injEq] at h
  refine ⟨h.1.trans ?_,h.2⟩
  rw [view,ByteMem.byte_of_wordView m wf (base j + s.regs 1)]
  rfl

theorem write_byte {j s t c m} (run : Steps (code j) 0 s (code j).length t c)
    (view : s.mem = ByteMem.wordView m) (on : s.mem (row j) ≠ 0)
    (op : s.regs 0 = 1) (hi : s.regs 1 < 256) (hv : s.regs 2 < 256) :
    t.regs 16 = s.regs 2 + 1 ∧
    t.mem = ByteMem.wordView (upd m (base j + s.regs 1) (s.regs 2)) := by
  have h := contract run
  simp [spec,on,Nat.not_le.mpr hi,op,hv] at h
  refine ⟨h.1,h.2.trans ?_⟩
  rw [view,packed _ _ _ hv]

/-- All data instructions must be either fixed metadata accesses or
single-byte accesses at the original request offset. -/
def Safe (j : Job) (i : Nat) (s : MSt) : Instr → Prop
  | .basic (.ld _ a) | .basic (.st a _) => s.regs a = row j ∨ s.regs a = row j + 1
  | .basic (.ldw k _ a) | .basic (.stw k a _) =>
    k = .b1 ∧ i < 256 ∧ s.regs a = base j + i
  | _ => True

-- Select just the facts live at this PC. Steps that leave those facts
-- unchanged preserve the predicate by reduction.
private def Inv (j : Job) (i : Nat) (pc : Int) (s : MSt) : Prop :=
  s.regs 1 = i ∧
  if pc < 2 then True else
  s.regs 17 = row j ∧
  if pc = 5 then s.regs 19 = 256 else
  if pc = 6 then s.regs 20 = 256 - i else
  if 7 ≤ pc ∧ pc ≤ 22 then
    i < 256 ∧ (if pc = 7 then True else s.regs 21 = (if pc = 8 then base j else base j + i))
  else if 26 ≤ pc ∧ pc ≤ 30 then s.regs 19 = row j + 1 else True

private def Check (j : Job) (i : Nat) (pc : Int) (op : Instr) : Prop :=
  ∀ s, Inv j i pc s → Safe j i s op ∧
    Inv j i (stepI op pc s).1 (stepI op pc s).2.1

private def All (P : Int → Instr → Prop) (k : Nat) : List Instr → Prop
  | [] => True
  | op :: ops => P k op ∧ All P (k+1) ops

private theorem lookup {P C} (h : All P 0 C) {pc op} (hf : fetch C pc = some op) :
    P pc op := by
  obtain ⟨hn,hlen,he⟩ := fetch_some hf
  suffices ∀ k n : Nat, All P k C → C[n]? = some op → P (↑(k+n)) op by
    simpa [Int.toNat_of_nonneg hn] using this 0 pc.toNat h he
  clear h he hf hlen
  induction C with
  | nil => simp
  | cons a l ih =>
    intro k n hc e
    cases n with
    | zero => simp at e; subst op; exact hc.1
    | succ n => rw [show k + n.succ = k+1+n by omega]; exact ih _ _ hc.2 e

private theorem checks (j : Job) (i : Nat) : All (Check j i) 0 (code j) := by
  simp [code,syscall,attempt,refund,compile,All]
  repeat' apply And.intro
  all_goals
    intro s h
    simp only [stepI]
    repeat' split
    all_goals first
      | exact ⟨trivial,h⟩
      | simp [Inv,Safe,execB,upd] at h ⊢
        first | exact h | simp [h] <;> omega

theorem prefix_safe {j s t pc c op} (path : Steps (code j) 0 s pc t c)
    (hf : fetch (code j) pc = some op) : Safe j (s.regs 1) t op := by
  have hs := checks j (s.regs 1)
  suffices ∀ {a u b v d}, Steps (code j) a u b v d → Inv j (s.regs 1) a u →
      Inv j (s.regs 1) b v by
    exact (lookup hs hf t (this path (by simp [Inv]))).1
  intro a u b v d run
  induction run with
  | refl => exact id
  | step f e _ ih =>
    intro h
    have next := (lookup hs f _ h).2
    rw [e] at next
    exact ih next

end FormLang.Sys.KBuffer
