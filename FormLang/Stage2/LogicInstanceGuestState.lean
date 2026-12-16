import FormLang.Stage2.LogicInstanceGuestCore

/-!
# Labels before publication

A mark either comes from the original parser or is justified by a fully
written fresh triple. It is a partial relation, not a total graph decoder.
The cache does not have a zero-initialized-RAM hypothesis. `prepare` and
`clear` will construct `State` from scratch.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

structure Header (d : Plan) (s : St) : Prop where
  pending : Pending s
  first : s.mem 5002 = d.first
  q : s.regs R.q = d.stop
  width : s.regs R.indices = d.width
  count : s.mem 1048576 = d.src.mem 1048576
  root : s.mem 1048577 = d.src.regs R.node
  script : ∀ i, 1048578 ≤ i → i < d.first + 524288 → s.mem i = d.src.mem i

structure Copy (d : Plan) (s : St) (p k a b : Nat) : Prop where
  low : d.stop ≤ p
  high : p + 3 ≤ s.regs R.out
  aligned : p % 3 = d.first % 3
  words : fields s.mem p = (k,a,b)

inductive Mark (d : Plan) (s : St) : Nat → Formula → Prop where
  | original {p f} : Seen d.name d.src p f → Mark d s p f
  | pred {p a i x} : Copy d s p 4 a i → Seen d.name d.src a (.atom x) → Mark d s p (.indexed x i)
  | imp {p a b x y} : Copy d s p 1 a b → Mark d s a x → Mark d s b y → Mark d s p (.imp x y)
  | conj {p a b x y} : Copy d s p 2 a b → Mark d s a x → Mark d s b y → Mark d s p (.conj x y)

structure Grows (d : Plan) (s t : St) : Prop where
  out : s.regs R.out ≤ t.regs R.out
  copies : ∀ i, d.stop + 524288 ≤ i → i < s.regs R.out + 524288 → t.mem i = s.mem i

/-- A traversal only changes cache cells for bodies no larger than the
current template. This strict bound in each recursive call is what keeps
an empty parent slot empty until `rebuild`. -/
structure Effects (d : Plan) (s t : St) (sp budget : Nat) : Prop extends Grows d s t where
  stack : ∀ i, 6000 ≤ i → i < sp → t.mem i = s.mem i
  writes : ∀ {p i}, d.RowAt p → i < d.width →
    t.mem (d.slot p i) = s.mem (d.slot p i) ∨
      s.mem (d.slot p i) = 0 ∧ ∃ b : Body, Seen d.name d.src p (b.specialize 0) ∧ sizeOf b ≤ budget

/-- Only tag-zero payloads are erased. The counter `q` never changes as
specialization appends more nodes to `out`. -/
def erased (d : Plan) (p : Nat) : Triple :=
  (d.tag p, if d.tag p = 0 then 0 else d.left p, d.right p)

structure State (d : Plan) (s : St) : Prop extends Header d s where
  lower : d.stop ≤ s.regs R.out
  upper : s.regs R.out ≤ 1298868
  aligned : s.regs R.out % 3 = d.first % 3
  rows : ∀ {p}, d.RowAt p → fields s.mem p = erased d p
  map : ∀ {p}, d.RowAt p → s.mem (5000000+p) = d.start p
  added : ∀ i, d.stop + 524288 ≤ i → i < s.regs R.out + 524288 → s.mem i < 2^64
  cache : ∀ {p i} {b : Body}, Seen d.name d.src p (b.specialize 0) → i < d.width →
    s.mem (d.slot p i) ≠ 0 → Mark d s (s.mem (d.slot p i)) (b.specialize (i+1))

variable {d : Plan} {s t u : St} {p k a b sp n i : Nat} {x y : Formula} {body : Body}

theorem Header.frame (h : Header d s) (q : t.regs R.q = s.regs R.q)
    (idx : t.regs R.indices = s.regs R.indices)
    (same : ∀ j, j = 5002 ∨ j = 524286 ∨ j = 524287 ∨
      1048576 ≤ j ∧ j < d.first + 524288 → t.mem j = s.mem j) : Header d t := by
  have := d.bounds
  exact ⟨⟨(same _ (by omega)).trans h.pending.1,(same _ (by omega)).trans h.pending.2⟩,
    (same _ (by omega)).trans h.first,q.trans h.q,idx.trans h.width,
    (same _ (by omega)).trans h.count,(same _ (by omega)).trans h.root,
    fun j lo hi => (same _ (by omega)).trans (h.script j lo hi)⟩

theorem fields_eq {m m' : RAM} (same : ∀ i, p+524288 ≤ i → i < p+524291 → m' i = m i) :
    fields m' p = fields m p := by
  rw [fields,fields,same (p+524288) (by omega) (by omega),
    same (p+524289) (by omega) (by omega),same (p+524290) (by omega) (by omega)]

theorem Copy.move (h : Copy d s p k a b) (grow : Grows d s t) : Copy d t p k a b := by
  have := h.low
  have := h.high
  exact ⟨h.low,Nat.le_trans h.high grow.out,h.aligned,
    (fields_eq fun i lo hi => grow.copies i (by omega) (by omega)).trans h.words⟩

theorem Copy.notOld (h : Copy d s p k a b) (seen : Seen d.name d.src p x) : False := by
  have : p + 3 ≤ d.stop := seen.row.2.1
  have := h.low
  omega

private theorem Copy.eq {k' a' b'} (l : Copy d s p k a b) (r : Copy d s p k' a' b') :
    k = k' ∧ a = a' ∧ b = b' := by simpa using l.words.symm.trans r.words

theorem Mark.unique (l : Mark d s p x) (r : Mark d s p y) : x = y := by
  induction l generalizing y with
  | original seen =>
    cases r with
    | original other => exact seen.unique other
    | pred c _ | imp c _ _ | conj c _ _ => exact False.elim (c.notOld seen)
  | pred c _ | imp c _ _ _ _ | conj c _ _ _ _ =>
    cases r with
    | original seen => exact False.elim (c.notOld seen)
    | pred c' _ | imp c' _ _ | conj c' _ _ =>
      obtain ⟨k,a,b⟩ := Copy.eq c c'
      cases k <;> cases a <;> cases b <;> first
      | (congr 1; apply Formula.atom.inj; apply Seen.unique <;> assumption)
      | (congr 1 <;> solve_by_elim)

theorem Mark.old (h : Mark d s p x) (row : d.RowAt p) : Seen d.name d.src p x := by
  have hi : p + 3 ≤ d.stop := row.2.1
  cases h with
  | original seen => exact seen
  | pred c _ | imp c _ _ | conj c _ _ => have := c.low; omega

theorem Mark.row (h : Mark d s p x) (lo : d.stop ≤ s.regs R.out) :
    Row d.first (s.regs R.out) p := by
  cases h with
  | original seen => exact ⟨seen.row.1,Nat.le_trans seen.row.2.1 lo,seen.row.2.2⟩
  | pred c _ | imp c _ _ | conj c _ _ =>
    have := c.low
    have := d.bounds
    exact ⟨by omega,c.high,c.aligned⟩

theorem Mark.pos (h : Mark d s p x) (st : State d s) : p ≠ 0 := by
  have := (h.row st.lower).1
  have := d.bounds
  omega

theorem Mark.move (h : Mark d s p x) (grow : Grows d s t) : Mark d t p x := by
  induction h with
  | original seen => exact .original seen
  | pred c atom => exact .pred (c.move grow) atom
  | imp c _ _ left right => exact .imp (c.move grow) left right
  | conj c _ _ left right => exact .conj (c.move grow) left right

namespace Effects

theorem trans (st : Effects d s t sp n) (tu : Effects d t u sp n) : Effects d s u sp n := by
  have := st.out
  refine ⟨⟨Nat.le_trans st.out tu.out, fun i lo hi =>
    (tu.copies i lo (by omega)).trans (st.copies i lo hi)⟩,
    fun i lo hi => (tu.stack i lo hi).trans (st.stack i lo hi), ?_⟩
  intro p i row bound
  rcases st.writes row bound with eq | wrote
  · rw [← eq]; exact tu.writes row bound
  · exact .inr wrote

theorem weaken {sp' n'} (h : Effects d s t sp n) (lo : sp' ≤ sp) (hi : n ≤ n') :
    Effects d s t sp' n' := by
  refine ⟨h.toGrows,fun i a b => h.stack i a (by omega),?_⟩
  intro p i row bound
  rcases h.writes row bound with eq | ⟨zero,b,seen,le⟩
  · exact .inl eq
  · exact .inr ⟨zero,b,seen,Nat.le_trans le hi⟩

theorem hit (h : Effects d s t sp n) (row : d.RowAt p) (hi : i < d.width)
    (live : s.mem (d.slot p i) ≠ 0) : t.mem (d.slot p i) = s.mem (d.slot p i) :=
  (h.writes row hi).resolve_right fun new => live new.1

theorem parent (h : Effects d s t sp n) (seen : Seen d.name d.src p (body.specialize 0))
    (hi : i < d.width) (lt : n < sizeOf body) : t.mem (d.slot p i) = s.mem (d.slot p i) := by
  rcases h.writes seen.row hi with eq | ⟨_,b,other,le⟩
  · exact eq
  cases specialize_inj (seen.unique other)
  omega

theorem same (mem : t.mem = s.mem) (out : t.regs R.out = s.regs R.out) : Effects d s t sp n :=
  ⟨⟨Nat.le_of_eq out.symm,fun _ _ _ => congrFun mem _⟩,fun _ _ _ => congrFun mem _,
    fun _ _ => .inl (congrFun mem _)⟩

end Effects

namespace State

theorem tag (h : State d s) (row : d.RowAt p) : s.mem (p+524288) = d.tag p :=
  congrArg Prod.fst (h.rows row)

theorem read (h : State d s) (orig : Original d.src p k a b) (nz : k ≠ 0) :
    s.mem (p+524288) = k ∧ s.mem (p+524289) = a ∧ s.mem (p+524290) = b := by
  have eq := h.rows orig.row
  have x := orig.words
  simp only [fields,Prod.mk.injEq] at x
  simpa only [fields,erased,Plan.tag,Plan.left,Plan.right,x.1,x.2.1,x.2.2,ite_eq_right nz,
    Prod.mk.injEq] using eq

theorem update (h : State d s) (q : t.regs R.q = s.regs R.q)
    (idx : t.regs R.indices = s.regs R.indices) (out : s.regs R.out ≤ t.regs R.out)
    (upper : t.regs R.out ≤ 1298868) (align : t.regs R.out % 3 = d.first % 3)
    (same : ∀ j, j < 6000 ∨ 260000 ≤ j ∧ j < s.regs R.out + 524288 ∨ 5000000 ≤ j →
      t.mem j = s.mem j)
    (fresh : ∀ i, s.regs R.out + 524288 ≤ i → i < t.regs R.out + 524288 → t.mem i < 2^64)
    (slots : ∀ {p i} {b : Body}, Seen d.name d.src p (b.specialize 0) → i < d.width →
      t.mem (d.slot p i) ≠ s.mem (d.slot p i) → Mark d t (t.mem (d.slot p i)) (b.specialize (i+1))) :
    State d t := by
  have := h.lower
  have := d.bounds
  have grow : Grows d s t := ⟨out,fun j lo hi => same j (by omega)⟩
  refine ⟨h.toHeader.frame q idx (fun j a => same j (by omega)),Nat.le_trans h.lower out,upper,
    align,?_,fun {p} row => (same _ (by omega)).trans (h.map row),?_,?_⟩
  · intro p row
    have hi : p+3 ≤ d.stop := row.2.1
    exact (fields_eq fun j l u => same j (by omega)).trans (h.rows row)
  · intro i lo hi
    by_cases old : i < s.regs R.out + 524288
    · rw [grow.copies i lo old]; exact h.added i lo old
    exact fresh i (by omega) hi
  · intro p i b seen bound live
    by_cases eq : t.mem (d.slot p i) = s.mem (d.slot p i)
    · rw [eq] at live ⊢; exact (h.cache seen bound live).move grow
    exact slots seen bound eq

theorem keep (h : State d s) (q : t.regs R.q = s.regs R.q)
    (idx : t.regs R.indices = s.regs R.indices) (out : t.regs R.out = s.regs R.out)
    (same : ∀ j, j < 6000 ∨ 10000 ≤ j → t.mem j = s.mem j) : State d t := by
  apply h.update q idx (Nat.le_of_eq out.symm) (out.symm ▸ h.upper) (out.symm ▸ h.aligned)
    (fun i a => same i (by omega)) (fun i lo hi => by omega)
  intro p i b seen bound ne
  exact False.elim (ne (same _ (.inr (Plan.slot_bounds seen.row bound).1)))

theorem regs (h : State d s) (q : t.regs R.q = s.regs R.q)
    (idx : t.regs R.indices = s.regs R.indices) (out : t.regs R.out = s.regs R.out)
    (same : t.mem = s.mem) : State d t := h.keep q idx out fun _ _ => congrFun same _

end State
end FormLang.Stage2.LogicParserGuest.Instances
