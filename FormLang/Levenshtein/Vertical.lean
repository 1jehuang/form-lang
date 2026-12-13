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

/-- The input registers are fixed. The two fresh destinations can be
    arbitrary, including the high registers used by simultaneous streams. -/
structure Layout where
  pos : Reg
  neg : Reg
  separate : neg ≠ pos
  free : ∀ r, r = pos ∨ r = neg → r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 6

def stream0 : Layout := ⟨0,1,by decide,by decide +kernel⟩
def stream1 : Layout := ⟨9,10,by decide,by decide +kernel⟩
def stream2 : Layout := ⟨11,12,by decide,by decide +kernel⟩
def stream3 : Layout := ⟨7,8,by decide,by decide +kernel⟩

variable (l : Layout)

def code : List Op :=
  [.mk .andNot l.neg 6 3, .mk .andNot l.pos 5 3, .mk .andNot l.pos l.pos 6]

def Valid (s : Vectors) := ∀ i, s 5 i &&& s 6 i = s 5 i

def Result (s t : Vectors) :=
  (∀ i, t l.neg i = s 3 i &&& ~~~(s 6 i) ∧
         t l.pos i = (~~~(s 3 i ||| ~~~(s 6 i)) ||| s 5 i)) ∧
  ∀ r : Reg, r ≠ l.pos → r ≠ l.neg → t r = s r

def Correct (ops : List Op) := ∀ s, Valid s → Result l s (ops.foldl effect s)

theorem correct : Correct l (code l) := by
  intro s valid
  obtain ⟨h3,h5,h6⟩ := l.free l.neg (.inr rfl)
  have p6 := (l.free l.pos (.inl rfl)).2.2
  constructor
  · intro i
    simp [code, effect, eval, put, l.separate, Ne.symm h3, Ne.symm h5, Ne.symm h6, Ne.symm p6]
    have bits (j : Nat) (hj : j < 64) :=
      MyersEncoding.reverse_bit (s 6 i)[j] (s 5 i)[j] (s 3 i)[j]
        (by simpa only [BitVec.getElem_and] using congrArg (fun x : Word => x[j]) (valid i))
    constructor
    · apply BitVec.eq_of_getElem_eq
      intro j hj
      simpa [MyersEncoding.backward] using congrArg Prod.fst (bits j hj)
    · apply BitVec.eq_of_getElem_eq
      intro j hj
      simpa [MyersEncoding.backward] using congrArg Prod.snd (bits j hj)
  · intro r h0 h1
    simp [code, effect, put, h0, h1]

/- One lane contains all six valid (A,B,X) combinations. A single operation
can create only one new column, so a two-instruction contender would have
to compute the two mandatory output columns in its two destinations. -/
private def witness : Vectors := fun r _ =>
  if r = 6 then 15 else if r = 5 then 3 else if r = 3 then 42 else 0

private theorem validWitness : Valid witness := fun _ => by change (3 : Word) &&& 15 = 3; decide

private abbrev col (s : Vectors) (r : Reg) := s r 0

/-- Even gifting the first required output (32), no single binary gate
    produces the second (7). These are the four input columns of the witness
    plus 32. The 100 cases are reduced by Lean's kernel, not an external SAT
    or native evaluation axiom. -/
private def source (i : Fin 5) : Word :=
  if i = 0 then 15 else if i = 1 then 3 else if i = 2 then 42 else if i = 3 then 0 else 32

private theorem impossible : ∀ g : Gate, ∀ i j : Fin 5, eval g (source i) (source j) ≠ 7 := by
  intro g; cases g <;> decide +kernel

private theorem present (r : Reg) : ∃ i, col witness r = source i := by
  unfold col witness
  split
  · exact ⟨0,rfl⟩
  split
  · exact ⟨1,rfl⟩
  split
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem cannot (s : Vectors) (hs : ∀ r, ∃ i, col s r = source i) (o : Op) :
    col (effect s o) o.dst ≠ 7 := by
  obtain ⟨i,ha⟩ := hs o.a
  obtain ⟨j,hb⟩ := hs o.b
  unfold col at *
  rw [effect_lane, ha, hb]
  exact impossible _ i j

private theorem outputs {ops : List Op} (h : Correct l ops) :
    col (ops.foldl effect witness) l.neg = 32 ∧ col (ops.foldl effect witness) l.pos = 7 := by
  obtain ⟨a,b⟩ := (h witness validWitness).1 0
  unfold col
  rw [a,b]
  decide

private theorem needWrite (r : Reg) (goal : Word) (nz : col witness r ≠ goal)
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

private theorem fresh (r : Reg) (hr : r = l.pos ∨ r = l.neg) : col witness r = 0 := by
  obtain ⟨h3,h5,h6⟩ := l.free r hr
  simp [col,witness,h3,h5,h6]

private theorem notTwo (p q : Op) (h : Correct l [p,q]) : False := by
  obtain ⟨m,v⟩ := outputs l h
  have a := needWrite l.neg 32 (by rw [fresh l _ (.inr rfl)]; decide) p q m
  have b := needWrite l.pos 7 (by rw [fresh l _ (.inl rfl)]; decide) p q v
  have first := cannot witness present p
  have last : col (effect (effect witness p) q) q.dst = 7 := b.resolve_left first
  have produced : col (effect witness p) p.dst = 32 := a.resolve_right (by rw [last]; decide)
  apply cannot (effect witness p) _ q last
  intro r
  by_cases eq : r = p.dst
  · subst r; exact ⟨4,produced⟩
  · unfold col; rw [effect_frame _ _ _ eq]; exact present r

theorem minimum (ops : List Op) (h : Correct l ops) : 3 ≤ ops.length := by
  match ops with
  | [] =>
    have v : col witness l.pos = 7 := (outputs l h).2
    rw [fresh l _ (.inl rfl)] at v; contradiction
  | [p] =>
    have v : col (effect witness p) l.pos = 7 := (outputs l h).2
    by_cases hp : l.pos = p.dst
    · rw [hp] at v; exact False.elim (cannot witness present p v)
    · have eq : col (effect witness p) l.pos = col witness l.pos := by
        unfold col; rw [effect_frame _ _ _ hp]
      rw [eq, fresh l _ (.inl rfl)] at v; contradiction
  | [p,q] => exact False.elim (notTwo l p q h)
  | _ :: _ :: _ :: _ => simp

open Hardware.LogicBlock

/-- Both floors hold for all accepted artifacts, including noncanonical ones. -/
theorem floors (bs : Bytes) (ops : List Op) (parsed : parse bs = some ops)
    (ok : Correct l ops) : 3 ≤ ops.length ∧ 12 ≤ bs.length := by
  have h := minimum l ops ok
  have bound := length_floor bs ops parsed
  exact ⟨h, by omega⟩

def generator : Fn iface .full := certify (Correct l) (code l) (correct l) (by
  intro xs h r
  have bounds := floors l _ xs (roundtrip_block xs) h
  cases r
  · exact bounds.1
  · exact bounds.2)

def bytes := assemble (post iface (generator l).body [])

theorem generated : bytes l = assemble (code l) := by
  change assemble (post iface (emit (code l)) []) = _
  rw [(emit_spec (code l) []).1, List.nil_append]

theorem literal : bytes stream0 = [0xc5,0xcd,0xdf,0xcb,0xc5,0xd5,0xdf,0xc3,0xc5,0xfd,0xdf,0xc6] := rfl

theorem executed (f : Features) (hf : enabled f) (s : Vectors) (h : Valid s) :
    ∃ t, run f (bytes l) s = some t ∧ Result l s t := by
  rw [generated, run_assembled f hf]
  exact ⟨_, rfl, correct l s h⟩

/-- One extra legal operation is a correct but strictly dominated contender. -/
theorem longer : Correct l (⟨.bor, 3, 3, 3⟩ :: code l) := by
  intro s hs
  have id : effect s ⟨.bor,3,3,3⟩ = s := by
    funext i j
    by_cases e : i = 3
    · subst i; simp [effect, eval]
    · simp [effect, put, e]
  rw [List.foldl_cons, id]
  exact correct l s hs

/-- Bridge each packed output bit to the mathematical edit cell. The caller
    must establish the input encoding and merged match bit. -/
theorem cell_bit (s t : Vectors) (result : Result l s t) (lane : Fin 4)
    (i : Nat) (hi : i < 64) (v h : Int) (e : Bool)
    (hv : -1 ≤ v ∧ v ≤ 1) (hh : -1 ≤ h ∧ h ≤ 1)
    (a : (s 6 lane)[i] = (MyersEncoding.horizontal h).1)
    (b : (s 5 lane)[i] = (MyersEncoding.horizontal h).2)
    (x : (s 3 lane)[i] = (e || (MyersEncoding.vertical v).1)) :
    ((t l.neg lane)[i], (t l.pos lane)[i]) = MyersEncoding.vertical (MyersEncoding.cell v h e - h) := by
  obtain ⟨m,p⟩ := result.1 lane
  have hbit : ((MyersEncoding.horizontal h).2 && (MyersEncoding.horizontal h).1) =
      (MyersEncoding.horizontal h).2 := by
    simp [MyersEncoding.horizontal]
    omega
  have transfer := (MyersEncoding.transition v h e hv hh).2.1
  rw [transfer, MyersEncoding.reverse_bit _ _ _ hbit, m, p]
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, a,b,x]

end FormLang.Levenshtein.Vertical
