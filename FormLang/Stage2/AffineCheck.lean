import FormLang.Sys.Encode
import FormLang.Backend.Rv64Proof

/-! Correctness of the 28-point equality test in `bootstrap/affine.form`.
Registers and sums are words modulo 2^64, not `Isa.execB`'s unbounded naturals.
This models the checker algorithm on a framed input. It does not establish
that the source parser or the compiled checker guest implements that model.
-/
namespace FormLang.Stage2.AffineCheck

abbrev Reg := Fin 27
abbrev Word := BitVec 64
abbrev Bank := Reg → Word

inductive Op where
  | li (dst : Reg) (value : Word)
  | add (dst left right : Reg)

inductive Term where
  | lit (value : Word)
  | input (src : Reg)

-- Evaluate each sum once. A chain of deferred functional updates would
-- recompute both operands on every read, exponential for repeated doubling.
private def execute (s : Vector Word 27) : Op → Vector Word 27
  | .li d v => s.set d.val v
  | .add d a b => s.set d.val (s[a.val] + s[b.val])

def run (code : List Op) (x : Bank) : Bank :=
  let s := code.foldl execute (Vector.ofFn x)
  fun i => s[i.val]

def step (x : Bank) (op : Op) : Bank := run [op] x

theorem run_nil (x : Bank) : run [] x = x := by
  funext i
  simp [run]

theorem run_cons (op : Op) (code : List Op) (x : Bank) :
    run (op :: code) x = run code (step x op) := by
  simp only [run, step, List.foldl_cons, List.foldl_nil, Vector.ofFn_getElem]

theorem step_li (x : Bank) (d : Reg) (v : Word) :
    step x (.li d v) = fun i => if i = d then v else x i := by
  funext i
  simp [step, run, execute, Vector.getElem_set, Fin.ext_iff, eq_comm]

/-- Both operands are read from the old bank, even if either is the destination. -/
theorem step_add (x : Bank) (d a b : Reg) :
    step x (.add d a b) = fun i => if i = d then x a + x b else x i := by
  funext i
  simp [step, run, execute, Vector.getElem_set, Fin.ext_iff, eq_comm]

def Term.eval (x : Bank) : Term → Word
  | .lit v => v
  | .input r => x r

/-- RHS terms always refer to the initial bank. Repetitions are significant. -/
def rhs (terms : List Term) (x : Bank) : Word := terms.foldl (fun v t => v + t.eval x) 0

/-- The guest writes one at offsets `100 + k` and `200 + k`. At offset 27
both writes are just outside their respective banks. -/
def point (k : Nat) : Bank := fun r => if r.val = k then 1 else 0

theorem point_zero : point 27 = fun _ => 0 := by
  funext r
  simp [point, Nat.ne_of_lt r.isLt]

-- The guest uses two saturating Sys subtractions, not wrapping subtraction.
private def equal (a b : Word) : Bool :=
  a.toNat - b.toNat == 0 && b.toNat - a.toNat == 0

private theorem equal_iff (a b : Word) : equal a b = true ↔ a = b := by
  simp only [equal, Bool.and_eq_true, beq_iff_eq, BitVec.toNat_eq]
  omega

private def loop (f g : Bank → Word) : Nat → Bool → Bool
  | 0, ok => ok
  | k + 1, ok => loop f g k (equal (f (point k)) (g (point k)) && ok)

/-- Decrement before each test: zero first, then unit vectors 26 down to 0.
Once a comparison fails the verdict stays false. -/
def check (code : List Op) (out : Reg) (terms : List Term) : Bool :=
  loop (fun x => run code x out) (rhs terms) 28 true

private theorem loop_iff (f g : Bank → Word) (n : Nat) (ok : Bool) :
    loop f g n ok = true ↔ (∀ k < n, f (point k) = g (point k)) ∧ ok = true := by
  induction n generalizing ok with
  | zero => simp [loop]
  | succ n ih => rw [loop, ih, Bool.and_eq_true, equal_iff, ← and_assoc, Nat.forall_lt_succ_right]

/-! Affine extension over the word ring. No division, cancellation by a
coefficient, or assumption about the absence of overflow is needed. -/

private def Affine (f : Bank → Word) : Prop := ∀ (x y : Bank) (a : Word),
  f (fun r => x r + a * y r) = f x + a * (f y - f (point 27))

private theorem Affine.const (v : Word) : Affine (fun _ => v) := by
  intro x y a
  simp

private theorem Affine.input (r : Reg) : Affine (fun x => x r) := by
  intro x y a
  simp [point_zero]

private theorem Affine.add {f g : Bank → Word} (hf : Affine f) (hg : Affine g) :
    Affine (fun x => f x + g x) := by
  intro x y a
  dsimp only
  rw [hf x y a, hg x y a]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.mul_add]
  ac_rfl

private theorem run_affine (code : List Op) (s : Bank → Bank)
    (h : ∀ r, Affine (fun x => s x r)) : ∀ r, Affine (fun x => run code (s x) r) := by
  induction code generalizing s with
  | nil => simpa only [run_nil] using h
  | cons op code ih =>
    simp only [run_cons]
    apply ih (fun x => step (s x) op)
    intro r
    cases op with
    | li d v =>
      by_cases e : r = d
      · simpa only [step_li, e, ↓reduceIte] using Affine.const v
      · simpa only [step_li, e, ↓reduceIte] using h r
    | add d a b =>
      by_cases e : r = d
      · simpa only [step_add, e, ↓reduceIte] using (h a).add (h b)
      · simpa only [step_add, e, ↓reduceIte] using h r

private theorem sum_affine (terms : List Term) (acc : Bank → Word) (h : Affine acc) :
    Affine (fun x => terms.foldl (fun v t => v + t.eval x) (acc x)) := by
  induction terms generalizing acc with
  | nil => exact h
  | cons t terms ih =>
    apply ih (fun x => acc x + t.eval x)
    apply h.add
    cases t with
    | lit v => exact Affine.const v
    | input r => exact Affine.input r

private theorem Affine.ext {f g : Bank → Word} (hf : Affine f) (hg : Affine g)
    (h : ∀ k < 28, f (point k) = g (point k)) (x : Bank) : f x = g x := by
  -- Restore the first n coordinates of x, starting from the sentinel.
  let y (n : Nat) : Bank := fun r => if r.val < n then x r else 0
  have zero := h 27 (by decide)
  have agree (n : Nat) (hn : n ≤ 27) : f (y n) = g (y n) := by
    induction n with
    | zero => simpa [point_zero, y] using zero
    | succ n ih =>
      have extend : y (n+1) = fun r => y n r + x ⟨n, hn⟩ * point n r := by
        funext r
        by_cases e : r.val = n
        · have eq : r = ⟨n, hn⟩ := Fin.ext e
          subst r
          simp [y, point]
        · have lt : r.val < n+1 ↔ r.val < n := by omega
          simp [y, point, e, lt]
      rw [extend, hf, hg, ih (by omega), h n (by omega), zero]
  have full : y 27 = x := by funext r; simp [y, r.isLt]
  rw [← full]
  exact agree 27 (by decide)

/-- Direct loop contract for implementations visiting point 27 through 0. -/
theorem check_points_iff (code : List Op) (out : Reg) (terms : List Term) :
    check code out terms = true ↔ ∀ k < 28, run code (point k) out = rhs terms (point k) := by
  rw [check, loop_iff, and_iff_left rfl]

/-- The 28 comparisons are necessary and sufficient for equality on all
27-register banks. This also covers the empty program and empty sum. -/
theorem check_iff (code : List Op) (out : Reg) (terms : List Term) :
    check code out terms = true ↔ ∀ x, run code x out = rhs terms x := by
  rw [check_points_iff]
  exact ⟨(run_affine code id Affine.input out).ext (sum_affine terms _ (Affine.const 0)),
    fun h k _ => h (point k)⟩

/-! The checker input at word 524288. This is the structural format after
`affine_source.form`, not a claim about which text produces which frame.
The hosted driver additionally compares the ISA span against the candidate
image and bounds the term count by the actual theorem text length. -/

def Op.instr : Op → Isa.Instr
  | .li d v => .basic (.li d.val v.toNat)
  | .add d a b => .basic (.add d.val a.val b.val)

def Term.words : Term → List Nat
  | .lit v => [0, v.toNat]
  | .input r => [1, r.val]

structure Frame where
  code : List Op
  out : Reg
  terms : List Term

def Frame.words (f : Frame) : List Nat :=
  f.code.length :: f.terms.length :: f.out.val ::
    (Isa.assemble (f.code.map Op.instr) ++ f.terms.flatMap Term.words)

private abbrev Counts (n m : Nat) := 0 < n ∧ n ≤ 131072 ∧ 0 < m ∧ m ≤ 131072

/-- At most 524288 image words and at most one term per allowed text byte. -/
def Frame.Bounded (f : Frame) : Prop := Counts f.code.length f.terms.length

private def readOp : List Nat → Option (Op × List Nat)
  | 0 :: d :: v :: 0 :: ws =>
    if h : d < 27 ∧ v < 2^64 then some (.li ⟨d, h.1⟩ (.ofNatLT v h.2), ws) else none
  | 1 :: d :: a :: b :: ws =>
    if h : d < 27 ∧ a < 27 ∧ b < 27 then
      some (.add ⟨d, h.1⟩ ⟨a, h.2.1⟩ ⟨b, h.2.2⟩, ws)
    else none
  | _ => none

private def readTerm : List Nat → Option (Term × List Nat)
  | 0 :: v :: ws => if h : v < 2^64 then some (.lit (.ofNatLT v h), ws) else none
  | 1 :: r :: ws => if h : r < 27 then some (.input ⟨r, h⟩, ws) else none
  | _ => none

private theorem readOp_iff (ws : List Nat) (op : Op) (rest : List Nat) :
    readOp ws = some (op, rest) ↔ ws = Isa.encode op.instr ++ rest := by
  constructor
  · intro h
    unfold readOp at h
    split at h <;> first | contradiction | split at h <;> cases h <;> rfl
  · rintro rfl
    cases op with
    | li d v => simp [Op.instr, Isa.encode, readOp, d.isLt, v.isLt]
    | add d a b => simp [Op.instr, Isa.encode, readOp, d.isLt, a.isLt, b.isLt]

private theorem readTerm_iff (ws : List Nat) (t : Term) (rest : List Nat) :
    readTerm ws = some (t, rest) ↔ ws = t.words ++ rest := by
  constructor
  · intro h
    unfold readTerm at h
    split at h <;> first | contradiction | split at h <;> cases h <;> rfl
  · rintro rfl
    cases t with
    | lit v => simp [Term.words, readTerm, v.isLt]
    | input r => simp [Term.words, readTerm, r.isLt]

-- Accumulate in reverse so that even the largest admitted spans can be
-- read without a call stack proportional to the number of records.
private def readMany {α : Type} (read : List Nat → Option (α × List Nat)) :
    Nat → List Nat → List α → Option (List α × List Nat)
  | 0, ws, acc => some (acc.reverse, ws)
  | n+1, ws, acc => do
    let (a, rest) ← read ws
    readMany read n rest (a :: acc)

private theorem readMany_iff {α : Type} {read : List Nat → Option (α × List Nat)}
    {emit : α → List Nat} (spec : ∀ ws a rest, read ws = some (a, rest) ↔ ws = emit a ++ rest)
    (n : Nat) (ws : List Nat) (xs : List α) (rest : List Nat) :
    readMany read n ws [] = some (xs, rest) ↔ xs.length = n ∧ ws = xs.flatMap emit ++ rest := by
  have aux (acc : List α) : readMany read n ws acc = some (xs, rest) ↔
      ∃ ys, ys.length = n ∧ ws = ys.flatMap emit ++ rest ∧ xs = acc.reverse ++ ys := by
    induction n generalizing ws acc with
    | zero => simp [readMany, eq_comm, and_comm]
    | succ n ih =>
      simp only [readMany, bind, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨⟨a, tail⟩, ha, h⟩
        obtain ⟨ys, len, body, out⟩ := (ih tail (a :: acc)).mp h
        rw [spec] at ha
        exact ⟨a :: ys, by simp [len], by simp [ha, body], by simp [out]⟩
      · rintro ⟨_ | ⟨a, ys⟩, len, body, out⟩
        · contradiction
        refine ⟨(a, ys.flatMap emit ++ rest), (spec ..).mpr (by simpa using body), ?_⟩
        exact (ih _ _).mpr ⟨ys, by simpa using len, rfl, by simpa using out⟩
  simpa using aux []

/-- Unlike `Isa.decodeAll`, reject nonzero literal padding. Also reject
unsupported opcodes, oversized literals, out-of-bank registers (including
the sentinel), empty or oversized counts, short records and trailing words. -/
def decodeFrame : List Nat → Option Frame
  | n :: m :: r :: ws =>
    if h : Counts n m ∧ r < 27 then do
      let (code, body) ← readMany readOp n ws []
      let (terms, rest) ← readMany readTerm m body []
      if rest = [] then some ⟨code, ⟨r, h.2⟩, terms⟩ else none
    else none
  | _ => none

/-- The decoder accepts exactly the bounded, canonical frames. In
particular no malformed record can pass by decoding to a truncated value. -/
theorem decodeFrame_iff (ws : List Nat) (f : Frame) :
    decodeFrame ws = some f ↔ f.Bounded ∧ ws = f.words := by
  have ops := readMany_iff (emit := fun op : Op => Isa.encode op.instr) readOp_iff
  have sums := readMany_iff readTerm_iff
  constructor
  · intro h
    unfold decodeFrame at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i bounds
    obtain ⟨⟨code, body⟩, a, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨terms, rest⟩, b, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    subst rest
    cases h
    obtain ⟨rfl, rfl⟩ := (ops ..).mp a
    obtain ⟨rfl, rfl⟩ := (sums ..).mp b
    exact ⟨bounds.1, by simp [Frame.words, Isa.assemble, List.flatMap_map]⟩
  · rintro ⟨bounds, rfl⟩
    rw [Frame.words, decodeFrame, dite_eq_left ⟨bounds, f.out.isLt⟩]
    refine Option.bind_eq_some_iff.mpr ⟨(f.code, f.terms.flatMap Term.words),
      (ops ..).mpr ⟨rfl, by simp [Isa.assemble, List.flatMap_map]⟩, ?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(f.terms, []), (sums ..).mpr ⟨rfl, by simp⟩, rfl⟩

def checkFrame (ws : List Nat) : Bool :=
  match decodeFrame ws with
  | some f => check f.code f.out f.terms
  | none => false

theorem checkFrame_iff (ws : List Nat) :
    checkFrame ws = true ↔ ∃ f : Frame, f.Bounded ∧ ws = f.words ∧
      ∀ x, run f.code x f.out = rhs f.terms x := by
  simp only [← and_assoc, ← decodeFrame_iff, ← check_iff]
  cases h : decodeFrame ws <;> simp [checkFrame, h]

/-! Execution of the *checked program*, not of the checker. The generic
simulation for `Isa.execB` needs a no-overflow hypothesis. Here we instead
prove the two allowed instruction cases against `Rv64.exec1` directly. -/

open Backend.Rv64

/-- The 27 source registers occupy RV64 x5 through x31. -/
def Matches (x : Bank) (s : RSt) : Prop := ∀ i : Reg, s.rd (5 + i.val) = (x i).toNat

private theorem Matches.set {x : Bank} {s : RSt} (h : Matches x s) (d : Reg) (v : Word) :
    Matches (fun i => if i = d then v else x i) (s.set (5 + d.val) v.toNat) := by
  intro i
  have nz : 5 + i.val ≠ 0 := by omega
  rw [rd_nz _ nz, set_x _ _ _ _ (by omega)]
  by_cases e : i = d
  · subst i; simp
  · have ne : i.val ≠ d.val := fun eq => e (Fin.ext eq)
    simpa [RSt.rd, nz, ne, e] using h i

private theorem wr_add (a b : Word) :
    wr ((a.toNat : Int) + b.toNat) = (a + b).toNat := by
  rw [BitVec.toNat_add]
  unfold wr
  omega

private theorem lower_one (C : List Isa.Instr) (pc : Nat) (op : Op) :
    ∃ chunk, lowerI C pc op.instr = .ok chunk ∧ (∀ i ∈ chunk, isSeq i = true) ∧
      ∀ (x : Bank) (s : RSt), Matches x s → Matches (step x op) (execL chunk s) := by
  have home (r : Reg) : reg r.val = .ok (5 + r.val) := ite_eq_left (Nat.le_of_lt_succ r.isLt)
  cases op with
  | li d v =>
    refine ⟨liS (5 + d.val) 12 (toS64 v.toNat), ?_, liS_seq _ _ _, ?_⟩
    · rw [Op.instr, lowerI, lowerUsing, lowerB, home, ite_eq_right (Nat.not_le.mpr v.isLt)]
      rfl
    · intro x s h
      rw [step_li, li_exec (by omega) v.isLt]
      exact h.set d v
  | add d a b =>
    refine ⟨[.add (5 + d.val) (5 + a.val) (5 + b.val)], ?_, by simp [isSeq], ?_⟩
    · rw [Op.instr, lowerI, lowerUsing, lowerB, home, home, home]
      rfl
    · intro x s h
      simp only [step_add, execL, List.foldl_cons, List.foldl_nil, exec1, h a, h b, wr_add]
      exact h.set d (x a + x b)

private theorem lower_list (C : List Isa.Instr) (pc : Nat) (code : List Op) :
    ∃ body, lowerFrom C pc (code.map Op.instr) = .ok (body ++ [.ecall]) ∧
      (∀ i ∈ body, isSeq i = true) ∧
      ∀ (x : Bank) (s : RSt), Matches x s → Matches (run code x) (execL body s) := by
  induction code generalizing pc with
  | nil => exact ⟨[], rfl, by simp, fun _ _ h => by rw [run_nil]; exact h⟩
  | cons op code ih =>
    obtain ⟨chunk, head, seq, one⟩ := lower_one C pc op
    obtain ⟨body, tail, rest, many⟩ := ih (pc+1)
    refine ⟨chunk ++ body, ?_, List.forall_mem_append.mpr ⟨seq, rest⟩, ?_⟩
    · rw [List.map_cons, lowerFrom, head, tail, List.append_assoc]
      rfl
    · intro x s h
      rw [run_cons, execL_append]
      exact many (step x op) _ (one x s h)

/-- The abstract RV64 lowering runs to its final ECALL for every matching
entry state, including when intermediate sums overflow any number of times. -/
theorem run_rv64 (code : List Op) :
    ∃ body : List RInstr, lowerA (code.map Op.instr) = .ok (body ++ [.ecall]) ∧
      ∀ (x : Bank) (s : RSt), Matches x s → ∃ t : RSt,
        RSteps (body ++ [.ecall]) 0 s body.length t body.length ∧ Matches (run code x) t := by
  obtain ⟨body, ok, seq, sim⟩ := lower_list (code.map Op.instr) 0 code
  refine ⟨body, ok, ?_⟩
  intro x s h
  refine ⟨execL body s, ?_, sim x s h⟩
  simpa using run_seq (body ++ [.ecall]) [.ecall] body [] s rfl seq

private theorem ordinary (code : List Op) : usesZeroTemp (code.map Op.instr) = false := by
  simp only [usesZeroTemp, List.any_eq_false, List.mem_map]
  rintro _ ⟨op, _, rfl⟩
  cases op with
  | add => exact Bool.false_ne_true
  | li d v =>
    rw [Op.instr]
    split
    · rename_i eq; simp at eq; omega
    · exact Bool.false_ne_true

/-- Acceptance identifies the exact ISA slice and the relocation emitter's
words. In the abstract RV64 semantics the corresponding program reaches its
ECALL with the claimed value, for arbitrary matching input registers. This
does not assert admission of an arbitrarily large program into an ELF. -/
theorem checkFrame_rv64 {ws : List Nat} (accepted : checkFrame ws = true) :
    ∃ f : Frame, f.Bounded ∧ ws = f.words ∧
      Isa.decodeAll ((ws.drop 3).take (4 * f.code.length)) = some (f.code.map Op.instr) ∧
      ∃ body : List RInstr, lowerA (f.code.map Op.instr) = .ok (body ++ [.ecall]) ∧
        Reloc.words (f.code.map Op.instr) = .ok ((body ++ [RInstr.ecall]).map RInstr.encode) ∧
        ∀ (x : Bank) (s : RSt), Matches x s → ∃ t : RSt,
          RSteps (body ++ [.ecall]) 0 s body.length t body.length ∧
          t.rd (5 + f.out.val) = (rhs f.terms x).toNat := by
  obtain ⟨f, bounds, rfl, claim⟩ := (checkFrame_iff ws).mp accepted
  obtain ⟨body, ok, sim⟩ := run_rv64 f.code
  refine ⟨f, bounds, rfl, ?_, body, ok, ?_, ?_⟩
  · have len := Isa.assemble_length (f.code.map Op.instr)
    rw [List.length_map] at len
    rw [Frame.words, ← len]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_left, Isa.decode_assemble]
  · rw [Reloc.words_eq, lower, lowerProgram, ordinary, ite_eq_right Bool.false_ne_true, ok]
    rfl
  · intro x s h
    obtain ⟨t, steps, result⟩ := sim x s h
    exact ⟨t, steps, by rw [result f.out, claim]⟩

end FormLang.Stage2.AffineCheck
