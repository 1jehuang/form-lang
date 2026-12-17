import FormLang.Stage2.ModuleGuestSafeForest

/-! A declaration pays for at most one new six-word node per consumed
character, even for failed lookups. Each text buffer and the declaration
counter can also spend the row's closing delimiter. This shared accounting
works across the transition from imported to local declarations. -/
namespace FormLang.Stage2.ModuleGuest.Safety

/-- The saved local cursor and both possible source windows. -/
def Saved (i : Nat) := i = 5002 ∨ (524288 ≤ i ∧ i < 1048576) ∨ 8500000 ≤ i

structure Row where
  base : Nat
  line : Nat
  stop : Nat
  mode : Nat
  seed : Mem
  left : base ≤ line
  right : line ≤ stop
  width : stop ≤ base + 786433
  cap : stop ≤ 9286433
  source : ∀ i, line ≤ i → i < stop → Saved i ∧ seed i ≤ 127

structure Credit (base p h n t count : Nat) : Prop where
  heap : h ≤ 3700000 + 6 * (p-base)
  names : 2100000 ≤ n ∧ n ≤ 2100000 + (p-base)
  terms : 2900000 ≤ t ∧ t ≤ 2900000 + (p-base)
  counted : count ≤ p-base

structure Frame (r : Row) (p : Nat) (m : Mem) (h n t o l e md : Nat) : Prop where
  saved : ∀ i, Saved i → m i = r.seed i
  forest : Forest h m
  heap : h ≤ 3700000 + 6 * (p-r.base)
  names : 2100000 ≤ n ∧ n ≤ 2100000 + (r.stop+1-r.base)
  terms : 2900000 ≤ t ∧ t ≤ 2900000 + (r.stop+1-r.base)
  count : m 524285 ≤ r.stop+1-r.base
  out : 1048576 ≤ o ∧ o ≤ 2097152
  line : l = r.line
  stop : e = r.stop
  mode : md = r.mode

abbrev OK (r : Row) (p : Nat) (s : St) := Frame r p s.mem (s.regs R.heap) (s.regs R.names)
  (s.regs R.terms) (s.regs R.out) (s.regs R.line) (s.regs R.stop) (s.regs R.mode)

/-- All row exits land at the same source cursor, with enough credit for
both the next row and the possible change of section. -/
def Next (r : Row) := ∀ {s : St}, OK r r.stop s → Guard B.next s

variable {r : Row} {b p q h n t o l e md i j v g k : Nat} {m u : Mem}

theorem Credit.mono (a : Credit b p h n t k) (le : p ≤ q) : Credit b q h n t k := by
  obtain ⟨_,_,_,_⟩ := a
  constructor <;> omega

theorem Frame.start (saved : ∀ i, Saved i → m i = r.seed i) (forest : Forest h m)
    (paid : Credit r.base r.line h n t (m 524285)) (out : 1048576 ≤ o ∧ o ≤ 2097152)
    (line : l = r.line) (stop : e = r.stop) (mode : md = r.mode) : Frame r r.line m h n t o l e md :=
  have room := paid.mono (Nat.le_succ_of_le r.right)
  ⟨saved,forest,paid.heap,room.names,room.terms,room.counted,out,line,stop,mode⟩

namespace Frame
variable (f : Frame r p m h n t o l e md)
include f

theorem credit (le : p ≤ r.stop+1) : Credit r.base (r.stop+1) h n t (m 524285) := by
  have := f.heap
  exact ⟨by omega,f.names,f.terms,f.count⟩

theorem mono (le : p ≤ q) : Frame r q m h n t o l e md := by
  have := f.heap
  exact { f with heap := by omega }

theorem limit (le : p ≤ r.stop) : h+6 ≤ 8500000 := by
  have := f.heap
  have := r.width
  omega

theorem room : n < 2900000 ∧ t < 3700000 ∧ m 524285 < 786435 := by
  have := f.names
  have := f.terms
  have := f.count
  have := r.width
  omega

theorem ascii (lo : r.line ≤ i) (hi : i < r.stop) : m i ≤ 127 := by
  obtain ⟨live,small⟩ := r.source i lo hi
  rwa [f.saved _ live]

theorem grow (same : Same m u) (forest : Forest g u) (bound : g ≤ 3700000 + 6 * (q-r.base)) :
    Frame r q u g n t o l e md := by
  refine ⟨?_,forest,bound,f.names,f.terms,?_,f.out,f.line,f.stop,f.mode⟩
  · intro j live
    exact (same j (by unfold Saved at live; unfold Outside; omega)).trans (f.saved j live)
  · rw [same 524285 (by unfold Outside; decide)]
    exact f.count

theorem mark (le : p ≤ r.stop) (node : Node h i) : Frame r p (Isa.upd m (i+3) 1) h n t o l e md := by
  have := f.limit le
  refine f.grow ?_ (f.forest.mark node) f.heap
  intro j away
  unfold Node at node; unfold Outside at away
  exact ite_eq_right (by omega)

theorem goal (le : p ≤ r.stop) (node : Node h i) (lt : j < k) (hi : k ≤ 9286433) :
    Frame r p (Isa.upd (Isa.upd m (i+4) j) (i+5) k) h n t o l e md := by
  have := f.limit le
  refine f.grow ?_ (f.forest.goal node lt hi) f.heap
  intro a away
  unfold Node at node; unfold Outside at away
  rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]

private theorem write (pos : (5003 ≤ i ∧ i ≤ 5005) ∨ i = 524285 ∨ (1048576 ≤ i ∧ i < 3700000))
    (inc : i = 524285 → v ≤ r.stop+1-r.base) : Frame r p (Isa.upd m i v) h n t o l e md := by
  refine ⟨?_,f.forest.frame ?_,f.heap,f.names,f.terms,?_,f.out,f.line,f.stop,f.mode⟩
  · intro j live
    unfold Saved at live
    rw [Isa.upd,ite_eq_right (by omega)]; exact f.saved _ live
  · intro j live; exact ite_eq_right (by omega)
  · rw [Isa.upd]; split
    · exact inc (by omega)
    · exact f.count

theorem scratch (pos : 5003 ≤ i ∧ i ≤ 5005) : Frame r p (Isa.upd m i v) h n t o l e md :=
  f.write (.inl pos) (by omega)

theorem counted (old : m 524285 ≤ r.line-r.base) :
    Frame r p (Isa.upd m 524285 (m 524285 + 1)) h n t o l e md := by
  have := r.left
  have := r.right
  exact f.write (.inr (.inl rfl)) (by omega)

theorem put (lo : 1048576 ≤ i) (hi : i < 3700000) : Frame r p (Isa.upd m i v) h n t o l e md :=
  f.write (.inr (.inr ⟨lo,hi⟩)) (by omega)

theorem advance (le : o ≤ i) (hi : i ≤ 2097152) : Frame r p m h n t i l e md :=
  { f with out := ⟨Nat.le_trans f.out.1 le,hi⟩ }

theorem send (le : o < 2097152) : Frame r p (Isa.upd m o v) h n t (o+1) l e md :=
  (f.put f.out.1 (by omega)).advance (by omega) le

theorem addName (le : n+1 ≤ 2100000 + (r.stop+1-r.base)) :
    Frame r p (Isa.upd m n v) h (n+1) t o l e md := by
  have := f.names.1
  have := f.room.1
  exact { f.put (i := n) (by omega) (by omega) with names := ⟨by omega,le⟩ }

theorem addTerm (le : t+1 ≤ 2900000 + (r.stop+1-r.base)) :
    Frame r p (Isa.upd m t v) h n (t+1) o l e md := by
  have := f.terms.1
  exact { f.put (by omega) f.room.2.1 with terms := ⟨by omega,le⟩ }

end Frame
end FormLang.Stage2.ModuleGuest.Safety
