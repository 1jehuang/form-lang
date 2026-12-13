import FormLang.Hardware.LogicBlock
import FormLang.Hardware.Avx2Logic
import FormLang.Levenshtein.Encoding

/-! A straight-line SIMD block, *not* a whole callable routine. The two
incoming horizontal bits are A = !PH (YMM6), B = MH (YMM5), B ⇒ A.
X = Eq | Mv is in YMM3. Preserve all registers except the two results.
Charge one instruction per register operation. No free input-dependent
branch inside the emitted fragment, even if its generator uses control flow. -/
namespace FormLang.Levenshtein.Vertical
open Hardware.RegisterFile Hardware.Avx2Logic

def code : List Op := [.mk .andNot 1 6 3, .mk .andNot 0 5 3, .mk .andNot 0 0 6]

def Valid (s : Vectors) := ∀ i, s 5 i &&& s 6 i = s 5 i

def Result (s t : Vectors) :=
  (∀ i, t 1 i = s 3 i &&& ~~~(s 6 i) ∧
         t 0 i = (~~~(s 3 i ||| ~~~(s 6 i)) ||| s 5 i)) ∧
  ∀ r : Reg, r ≠ 0 → r ≠ 1 → t r = s r

def Correct (ops : List Op) := ∀ s, Valid s → Result s (ops.foldl effect s)

theorem correct : Correct code := by
  intro s valid
  constructor
  · intro i
    simp [code, effect, eval, put]
    have h := valid i
    bv_decide
  · intro r h0 h1
    simp [code, effect, put, h0, h1]

/- One lane contains all six valid (A,B,X) combinations. A single operation
can create only one new column, so a two-instruction contender would have
to compute the two mandatory output columns in its two destinations. -/
private def witness : Vectors := fun r _ =>
  if r = 6 then 15 else if r = 5 then 3 else if r = 3 then 42 else 0

private theorem validWitness : Valid witness := fun _ => by change (3 : Word) &&& 15 = 3; decide

private abbrev col (s : Vectors) (r : Reg) := (s r 0).truncate 6
private def index (r : Reg) : BitVec 4 :=
  if r = 6 then 5 else if r = 5 then 0 else if r = 3 then 6 else 9
private def opcode : Gate → BitVec 2
  | .band => 0 | .bor => 1 | .bxor => 2 | .andNot => 3

private theorem sourceCol (r : Reg) (tmp : MyersEncoding.T) :
    col witness r = MyersEncoding.input (index r) tmp := by
  simp only [col, witness, index]
  split
  · rfl
  split
  · rfl
  split <;> rfl

private theorem opCol (s : Vectors) (o : Op) :
    col (effect s o) o.dst = MyersEncoding.gate (opcode o.gate) (col s o.a) (col s o.b) := by
  simp only [col, effect_lane]
  cases o.gate <;> simp [eval, opcode, MyersEncoding.gate] <;> bv_decide

private def nextIndex (d r : Reg) : BitVec 4 := if r = d then 8 else index r

private theorem after (o : Op) (r : Reg) :
    col (effect witness o) r = MyersEncoding.input (nextIndex o.dst r) (col (effect witness o) o.dst) := by
  by_cases h : r = o.dst
  · subst r; simp [nextIndex, MyersEncoding.input]
  · unfold col
    rw [effect_frame _ _ _ h]
    simp only [nextIndex, h, ↓reduceIte]
    exact sourceCol _ _

private theorem outputs {ops : List Op} (h : Correct ops) :
    col (ops.foldl effect witness) 1 = 32 ∧ col (ops.foldl effect witness) 0 = 7 := by
  obtain ⟨a,b⟩ := (h witness validWitness).1 0
  unfold col
  rw [a,b]
  decide

private theorem needWrite (r : Reg) (goal : MyersEncoding.T) (nz : col witness r ≠ goal)
    (p q : Op) (h : col (effect (effect witness p) q) r = goal) :
    col (effect witness p) p.dst = goal ∨ col (effect (effect witness p) q) q.dst = goal := by
  by_cases hq : r = q.dst
  · exact .inr (hq ▸ h)
  unfold col at h
  rw [effect_frame _ _ _ hq] at h
  by_cases hp : r = p.dst
  · subst r; exact .inl h
  · rw [effect_frame _ _ _ hp] at h
    exact False.elim (nz h)

private theorem notTwo (p q : Op) (h : Correct [p,q]) : False := by
  obtain ⟨m,v⟩ := outputs h
  have a := needWrite 1 32 (by decide) p q m
  have b := needWrite 0 7 (by decide) p q v
  have impossible := MyersEncoding.no_two (opcode p.gate) (opcode q.gate)
    (index p.a) (index p.b) (nextIndex p.dst q.a) (nextIndex p.dst q.b)
  dsimp only at impossible
  rw [← sourceCol, ← sourceCol, ← opCol, ← after, ← after, ← opCol] at impossible
  apply impossible
  rcases a with h1|h1 <;> rcases b with h2|h2
  · rw [h1] at h2; contradiction
  · rw [h1,h2]; unfold MyersEncoding.target; decide
  · rw [h1,h2]; unfold MyersEncoding.target; decide
  · rw [h1] at h2; contradiction

theorem minimum (ops : List Op) (h : Correct ops) : 3 ≤ ops.length := by
  match ops with
  | [] => have := (outputs h).1; contradiction
  | [p] =>
    obtain ⟨m,v⟩ := outputs h
    simp only [List.foldl_cons, List.foldl_nil, col] at m v
    by_cases h1 : (1 : Reg) = p.dst
    · rw [effect_frame _ _ 0 (by rw [← h1]; decide)] at v; contradiction
    · rw [effect_frame _ _ 1 h1] at m; contradiction
  | [p,q] => exact False.elim (notTwo p q h)
  | _ :: _ :: _ :: _ => simp

open Hardware.LogicBlock

/-- Both floors hold for all accepted artifacts, including noncanonical ones. -/
theorem floors (bs : Bytes) (ops : List Op) (parsed : parse bs = some ops)
    (ok : Correct ops) : 3 ≤ ops.length ∧ 12 ≤ bs.length := by
  have h := minimum ops ok
  have bound := length_floor bs ops parsed
  exact ⟨h, by omega⟩

def generator : Fn iface .full := certify Correct code correct (by
  intro xs h r
  have bounds := floors _ xs (roundtrip_block xs) h
  cases r
  · exact bounds.1
  · exact bounds.2)

def bytes := assemble (post iface generator.body [])

theorem generated : bytes = assemble code := by
  change assemble (post iface (emit code) []) = _
  rw [(emit_spec code []).1, List.nil_append]

theorem literal : bytes = [0xc5,0xcd,0xdf,0xcb,0xc5,0xd5,0xdf,0xc3,0xc5,0xfd,0xdf,0xc6] := rfl

theorem executed (f : Features) (hf : enabled f) (s : Vectors) (h : Valid s) :
    ∃ t, run f bytes s = some t ∧ Result s t := by
  rw [generated, run_assembled f hf]
  exact ⟨_, rfl, correct s h⟩

/-- One extra legal operation is a correct but strictly dominated contender. -/
theorem longer : Correct (⟨.bor, 3, 3, 3⟩ :: code) := by
  intro s hs
  have id : effect s ⟨.bor,3,3,3⟩ = s := by
    funext i j
    by_cases e : i = 3
    · subst i; simp [effect, eval]
    · simp [effect, put, e]
  rw [List.foldl_cons, id]
  exact correct s hs

end FormLang.Levenshtein.Vertical
