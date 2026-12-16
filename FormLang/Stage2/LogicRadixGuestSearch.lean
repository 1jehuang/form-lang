import FormLang.Stage2.LogicRadixGuestSplice

/-!
# The two descents and the separating bit

`Tree.search` proves that the first descent either returns the exact
existing key or selects an unequal leaf. In the latter case the highest
difference is necessarily a skipped level. A second descent stopping at
that level has the `Edit` certificate needed to insert the new row there.
-/
namespace FormLang.Stage2.LogicParserGuest.Radix

variable {m owner f : RAM} {h a n lo p s t i c k : Nat} {d : Bool}

private theorem other {d e : Bool} (ne : d ≠ e) : d = !e := by
  cases d <;> cases e <;> first | rfl | contradiction

private theorem separate (b : band n (base n lo d) k) : ¬band n (base n lo (!d)) k := by
  intro alt
  exact (show ∀ d : Bool, d ≠ !d by decide) d (b.direction.symm.trans alt.direction)

private theorem Edit.here (old : Tree m owner h a f n (base n lo d) (m s))
    (empty : ∀ j, band n (base n lo (!d)) j → f j = 0) (b : band n (base n lo (!d)) k) :
    Edit m owner h a f k (n+1) lo s s n (lo+2^n) := by
  refine ⟨.inl rfl,?_⟩
  intro m' x out w
  rw [w.parent]
  refine .fork ⟨w.lower,Nat.le_refl _,w.aligned,ite_eq_left rfl,w.threshold,w.bit⟩ ?_
  intro e
  by_cases eq : e = d
  · subst e
    have child := w.oldChild
    rw [b.direction,Bool.not_not] at child
    rw [child]
    apply w.move old (out.down d).away
    simpa only [Bool.not_not] using separate b
  · rw [other eq,← b.direction,w.newChild,b.direction]
    exact Tree.singleton b w.pos w.leaf empty

private theorem Edit.skip (ed : Edit m owner h a f k n (base n lo d) s t i c)
    (empty : ∀ j, band n (base n lo (!d)) j → f j = 0) (b : band n (base n lo d) k) :
    Edit m owner h a f k (n+1) lo s t i c := by
  refine ⟨ed.below.up,fun out w => .skip (ed.fix (out.down d) w) ?_⟩
  intro j r
  exact (ite_eq_right (show j ≠ k from fun e => separate b (e ▸ r))).trans (empty j r)

private theorem Edit.fork (ed : Edit m owner h a f k n (base n lo d) (link p d) t i c)
    (atSlot : m s = p) (br : Branch m owner h a n lo p)
    (sub : ∀ e, Tree m owner h a f n (base n lo e) (m (link p e)))
    (b : band n (base n lo d) k) : Edit m owner h a f k (n+1) lo s t i c := by
  have below := ed.below.fork br
  refine ⟨.inr below,?_⟩
  intro m' x out w
  have slot : m' s = p := by
    refine (w.frame s (out.slot.imp_right fun r => ⟨r.1,r.2.1⟩) ?_).trans atSlot
    obtain ⟨q,e,bi,eq⟩ := below
    have := out.away q bi
    have := link.range q e
    omega
  have par := ed.below.parent br
  have := link.range p d
  have := br.start
  have := br.bound
  rw [slot]
  refine .fork ⟨br.start,by omega,br.aligned,(ite_eq_right (show p ≠ h by omega)).trans br.root,
    (w.frame p (.inr (by omega)) (by omega)).trans br.threshold,
    (w.frame (p+1) (.inr (by omega)) (by omega)).trans br.bit⟩ ?_
  intro e
  by_cases eq : e = d
  · subst e; exact ed.fix (br.outside d) w
  · have := link.range p e
    have ne : link p e ≠ link p d := fun same => eq (link.injective p same)
    rw [w.frame (link p e) (.inr (by omega)) (by omega)]
    exact w.move (sub e) (fun _ bi => ed.below.sibling br eq bi)
      (fun r => eq (r.direction.symm.trans b.direction))

def Search (m owner : RAM) (h a : Nat) (f : RAM) (k n lo s : Nat) : Prop :=
  ∃ j y, Scan m k 0 s j ∧ band n lo y ∧ f y = m j ∧ 0 < m j ∧ m j < 10000000 ∧
    (k = y ∨ (f k = 0 ∧ ∃ t i c, Diff k y n lo i c ∧ Scan m k (5010+i) s t ∧
      Edit m owner h a f k n lo s t i c))

private theorem Search.skip (search : Search m owner h a f k n (base n lo d) s)
    (empty : ∀ j, band n (base n lo (!d)) j → f j = 0) (b : band n (base n lo d) k) :
    Search m owner h a f k (n+1) lo s := by
  obtain ⟨j,y,scan,r,eq,pos,lt,res⟩ := search
  refine ⟨j,y,scan,r.up,eq,pos,lt,res.imp_right ?_⟩
  rintro ⟨miss,t,i,c,diff,walk,edit⟩
  exact ⟨miss,t,i,c,.same b.direction r.direction diff,walk,edit.skip empty b⟩

private theorem Search.fork (search : Search m owner h a f k n (base n lo d) (link p d))
    (atSlot : m s = p) (br : Branch m owner h a n lo p)
    (sub : ∀ e, Tree m owner h a f n (base n lo e) (m (link p e)))
    (b : band n (base n lo d) k) : Search m owner h a f k (n+1) lo s := by
  obtain ⟨j,y,scan,r,eq,pos,lt,res⟩ := search
  refine ⟨j,y,br.scan atSlot (Nat.zero_le _) b.direction scan,r.up,eq,pos,lt,res.imp_right ?_⟩
  rintro ⟨miss,t,i,c,diff,walk,edit⟩
  exact ⟨miss,t,i,c,.same b.direction r.direction diff,
    br.scan atSlot (Nat.add_le_add_left (Nat.le_of_lt diff.lt) _) b.direction walk,edit.fork atSlot br sub b⟩

theorem Tree.search (tr : Tree m owner h a f n lo p) (atSlot : m s = p) (b : band n lo k) :
    Search m owner h a f k n lo s := by
  induction tr generalizing s with
  | @tip lo p pos lt eq =>
    rw [← atSlot] at pos lt eq
    refine ⟨s,lo,.stop (.inl lt),⟨Nat.le_refl _,Nat.lt_succ_self _⟩,eq,pos,lt,.inl ?_⟩
    unfold band at b; simp only [Nat.pow_zero] at b; omega
  | @skip n lo p d old empty ih =>
    by_cases same : side k (lo+2^n) = d
    · have keyIn := b.down
      rw [same] at keyIn
      exact (ih atSlot keyIn).skip empty keyIn
    · obtain ⟨j,y,scan,r,eq,pos,lt⟩ := old.seek atSlot k
      have keyIn := b.down
      rw [other same] at keyIn
      rw [← atSlot] at old
      exact ⟨j,y,scan,r.up,eq,pos,lt,.inr ⟨empty _ keyIn,s,n,lo+2^n,
        .split (by rw [r.direction]; exact same),.stop old.lower,.here old empty keyIn⟩⟩
  | @fork n lo p br sub ih => exact (ih _ rfl b.down).fork atSlot br sub b.down

end FormLang.Stage2.LogicParserGuest.Radix
