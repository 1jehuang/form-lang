import FormLang.Stage2.RegisterGuestSafeScanTrie

/-! RAM and resource invariants for the two consecutive scans. At most
one five-word node and one triple are charged per byte. An unfinished
name reserves its triple before returning to `classify`. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Lexing

/-- The only control information needed about the fixed keyword text. -/
def Space (p : Nat) := p = 5009 ∨ p = 5012 ∨ p = 5017

def KeyByte (p c : Nat) :=
  (Space p ∧ c = 32) ∨ (¬Space p ∧ 97 ≤ c ∧ c ≤ 122)

structure Source (stop : Nat) (m : Nat → Nat) : Prop where
  lo : 524288 ≤ stop
  hi : stop ≤ 655360
  zero : m stop = 0
  ascii : ∀ p, 524288 ≤ p → p < stop → m p ≤ 127

structure Input (stop : Nat) (m : Nat → Nat) : Prop extends Source stop m where
  keys : ∀ p, 5000 ≤ p → p < 5025 → KeyByte p (m p)
  last : m 5025 = 0

/-- Literal payloads and gap words need no bounds beyond representation.
Only the aligned tag words may be used as names in a later pass. -/
def Tag (h v : Nat) := v ≠ 0 ∧ (2000000 ≤ v → Node h v)

structure Data (stop h k : Nat) (m : Nat → Nat) : Prop where
  input : Input stop m
  forest : Forest h m
  floor : 1500000 ≤ k
  stride : k % 3 = 0
  tags : ∀ i, 1500000 ≤ i → i < k → i % 3 = 0 → Tag h (m i)

variable {stop h g k i v p q d : Nat} {m n : Nat → Nat}

theorem Source.frame (src : Source stop m)
    (same : ∀ j, 524288 ≤ j → j ≤ 655360 → n j = m j) : Source stop n := by
  refine ⟨src.lo,src.hi,(same _ src.lo src.hi).trans src.zero,?_⟩
  intro j lo hi
  rw [same _ lo (Nat.le_trans (Nat.le_of_lt hi) src.hi)]
  exact src.ascii j lo hi

theorem Input.frame (input : Input stop m) (same : ∀ j, j ≤ 655360 → j ≠ 5050 → n j = m j) :
    Input stop n := by
  refine ⟨input.toSource.frame (fun j lo hi => same j hi (by omega)),?_,
    (same _ (by decide) (by decide)).trans input.last⟩
  intro j lo hi
  rw [same _ (by omega) (by omega)]
  exact input.keys j lo hi

theorem Data.grow (a : Data stop h k m) (hi : k < 2000000) (mono : h ≤ g)
    (same : ∀ j, Outside j → n j = m j) (forest : Forest g n) : Data stop g k n := by
  refine ⟨a.input.frame (fun j hj ne => same j ⟨by omega,ne⟩),forest,a.floor,a.stride,?_⟩
  intro j lo lt align
  rw [same j ⟨by omega,by omega⟩]
  obtain ⟨nz,ok⟩ := a.tags j lo lt align
  refine ⟨nz,fun big => ?_⟩
  obtain ⟨left,right,mod⟩ := ok big
  exact ⟨left,by omega,mod⟩

theorem Data.put (a : Data stop h k m) (lo : k ≤ i) (hi : i < 2000000) :
    Data stop h k (Isa.upd m i v) := by
  have := a.floor
  refine ⟨a.input.frame ?_,a.forest.frame ?_,a.floor,a.stride,?_⟩
  · intro j hj _; exact ite_eq_right (show j ≠ i by omega)
  · intro j hj; exact ite_eq_right (show j ≠ i by omega)
  · intro j left right align
    rw [Isa.upd,ite_eq_right (by omega)]
    exact a.tags j left right align

theorem Data.commit (a : Data stop h k m) (ok : Tag h (m k)) : Data stop h (k+3) m := by
  have := a.stride
  refine ⟨a.input,a.forest,Nat.le_trans a.floor (Nat.le_add_right _ _),by omega,?_⟩
  intro j lo hi align
  by_cases eq : j = k
  · exact eq ▸ ok
  · exact a.tags j lo (by omega) align

/-- `pending` is zero at the root and three while consuming a name.
`Earned` counts the last letters already scanned, `Paid` the boundaries
already crossed. The difference can be the one pending name. -/
def Earned (p k : Nat) :=
  (5008 < p → 1500003 ≤ k) ∧ (5011 < p → 1500006 ≤ k) ∧
  (5016 < p → 1500009 ≤ k) ∧ (5024 < p → 1500012 ≤ k)

def Paid (p k : Nat) :=
  (5009 < p → 1500003 ≤ k) ∧ (5012 < p → 1500006 ≤ k) ∧
  (5017 < p → 1500009 ≤ k) ∧ (5025 < p → 1500012 ≤ k)

def Used (p : Nat) := if p < 524288 then p - 5000 else 25 + (p - 524288)

def Place (stop p : Nat) := (5000 ≤ p ∧ p ≤ 5025) ∨ (524288 ≤ p ∧ p ≤ stop)

structure Bounds (stop p h k pending : Nat) (m : Nat → Nat) : Prop extends Data stop h k m where
  place : Place stop p
  heap : h ≤ 2000000 + 5 * Used p
  cursor : k + pending ≤ 1500000 + 3 * Used p
  paid : Paid p k
  earned : Earned p (k + pending)

theorem Bounds.max (b : Bounds stop p h k d m) :
    p ≤ 655360 ∧ h ≤ 3000000 ∧ k + 3 < 2000000 := by
  have pos := b.place
  have := b.input.hi
  unfold Place at pos
  have used : Used p ≤ 131097 := by unfold Used; split <;> omega
  have := b.heap
  have := b.cursor
  omega

theorem Bounds.put (b : Bounds stop p h k d m) (lo : k ≤ i) (hi : i < 2000000) :
    Bounds stop p h k d (Isa.upd m i v) :=
  ⟨b.toData.put lo hi,b.place,b.heap,b.cursor,b.paid,b.earned⟩

theorem Bounds.commit (b : Bounds stop p h k 3 m) (ok : Tag h (m k)) :
    Bounds stop p h (k+3) 0 m := by
  have old := b.paid
  have paid : Paid p (k+3) := by unfold Paid at *; omega
  exact ⟨b.toData.commit ok,b.place,b.heap,b.cursor,paid,b.earned⟩

theorem Bounds.source (b : Bounds stop p h k 0 m) (lo : 524288 ≤ p)
    (step : p < q) (hi : q ≤ stop) : Bounds stop q h k 3 m := by
  have used : Used p < Used q := by
    unfold Used; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have floor := b.earned.2.2.2 (by omega)
  have := b.heap
  have := b.cursor
  exact ⟨b.toData,.inr ⟨by omega,hi⟩,by omega,by omega,by unfold Paid; omega,
    by unfold Earned; omega⟩

theorem Bounds.free (b : Bounds stop p h k 3 m) (lo : 524288 ≤ p) :
    Bounds stop p h k 0 m := by
  have floor := b.paid.2.2.2 (by omega)
  have := b.cursor
  exact ⟨b.toData,b.place,b.heap,by omega,b.paid,by unfold Earned; omega⟩

theorem Bounds.space (b : Bounds stop p h k 0 m) (key : Space p) :
    Bounds stop (p+1) h k 0 m := by
  unfold Space at key
  have used : Used p < Used (p+1) := by
    unfold Used; rw [ite_eq_left (by omega),ite_eq_left (by omega)]; omega
  have := b.heap
  have := b.cursor
  have earned := b.earned
  unfold Earned at earned
  refine ⟨b.toData,.inl ⟨by omega,by omega⟩,by omega,by omega,?_,?_⟩
  · unfold Paid; omega
  · unfold Earned; omega

theorem Bounds.redirect (b : Bounds stop 5025 h k 0 m) : Bounds stop 524288 h k 0 m := by
  have floor := b.earned.2.2.2 (by decide)
  exact ⟨b.toData,.inr ⟨Nat.le_refl _,b.input.lo⟩,b.heap,b.cursor,by unfold Paid; omega,
    by unfold Earned; omega⟩

theorem Bounds.step (b : Bounds stop p h k d m) (big : 32 < m p)
    (mono : h ≤ g) (limit : g ≤ h + 5) (same : ∀ j, Outside j → n j = m j)
    (f : Forest g n) : Bounds stop (p+1) g k 3 n := by
  have advance : Place stop (p+1) ∧ Used p < Used (p+1) ∧ ¬Space p := by
    rcases b.place with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · have lt : p < 5025 := by
        by_cases eq : p = 5025
        · rw [eq,b.input.last] at big; omega
        · omega
      have key := b.input.keys p lo lt
      refine ⟨.inl ⟨by omega,by omega⟩,?_,?_⟩
      · unfold Used; rw [ite_eq_left (by omega),ite_eq_left (by omega)]; omega
      · exact (key.resolve_left (fun pair => by have := pair.2; omega)).1
    · have lt : p < stop := by
        by_cases eq : p = stop
        · rw [eq,b.input.zero] at big; omega
        · omega
      refine ⟨.inr ⟨by omega,lt⟩,?_,by unfold Space; omega⟩
      unfold Used; rw [ite_eq_right (by omega),ite_eq_right (by omega)]; omega
  obtain ⟨place,used,ne⟩ := advance
  have := b.max.2.2
  have := b.heap
  have := b.cursor
  have := b.floor
  have notLast : p ≠ 5025 := by
    intro eq; rw [eq,b.input.last] at big; omega
  have paid := b.paid
  unfold Space at ne
  unfold Paid at paid
  refine ⟨b.toData.grow (by omega) mono same f,place,by omega,by omega,?_,?_⟩
  · unfold Paid; omega
  · unfold Earned; omega

end FormLang.Stage2.RegisterGuest.Safety.Lexing
