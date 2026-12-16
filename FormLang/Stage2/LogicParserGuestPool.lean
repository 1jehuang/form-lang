import FormLang.Stage2.LogicParserGuestAllocate

/-! The dictionary only exposes complete names, not intermediate prefixes.
`Pool` couples its ordinary spellings to allocated, reversed trie paths.
Already emitted words remain valid even across a later extension, a repeat
spelling or a store of the same keyword key. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes Identifier keywordKey)

structure Pool (m : Mem) (h : Nat) (f a : Names) : Prop where
  trie : Trie m h f
  cap : h ≤ 4310720
  exposed : ∀ {w}, a w ≠ 0 → f w.reverse = a w ∧ Identifier w ∧
    m (a w + 3) = keywordKey w ∧ m (5000000 + a w) = 0

variable {m m' : Mem} {f a b : Names} {p h c : Nat} {w : Bytes}

/-- Lexer status, input and token storage all lie in this interval. -/
def Below (m m' : Mem) : Prop := ∀ i, 5001 ≤ i → i < 3000000 → m' i = m i

theorem Below.refl : Below m m := fun _ _ _ => rfl

theorem Below.trans {m''} (l : Below m m') (r : Below m' m'') : Below m m'' :=
  fun i lo hi => (r i lo hi).trans (l i lo hi)

theorem Pool.initial (root : m 5000 = 0) : Pool m 3000000 (fun _ => 0) (fun _ => 0) :=
  ⟨Trie.initial root, by decide, fun bad => (bad rfl).elim⟩

theorem Pool.bounds (pool : Pool m h f a) (live : a w ≠ 0) :
    3000000 ≤ a w ∧ a w + 5 ≤ h ∧ a w % 5 = 0 := by
  have used := (pool.exposed live).1
  have bounds := pool.trie.bounds (w := w.reverse) (by rwa [used])
  rwa [used] at bounds

theorem Pool.dictionary (pool : Pool m h f a) : Dictionary m a := by
  refine ⟨fun live => (pool.exposed live).2.1,?_,fun live => (pool.bounds live).2.2,?_,
    fun live => (pool.exposed live).2.2.1,?_,fun live => (pool.exposed live).2.2.2⟩
  · intro w live; have := pool.bounds live; have := pool.cap; omega
  · intro v w x y
    refine ⟨fun eq => ?_,congrArg a⟩
    rw [← (pool.exposed x).1, ← (pool.exposed y).1] at eq
    exact List.reverse_inj.mp (pool.trie.inj (by rwa [(pool.exposed x).1]) eq)
  · intro w live
    have used := (pool.exposed live).1
    rw [← used]; exact pool.trie.index (by rwa [used])

theorem Pool.frame (pool : Pool m h f a)
    (same : ∀ i, i = 5000 ∨ 3000000 ≤ i → m' i = m i) : Pool m' h f a := by
  refine ⟨pool.trie.frame (fun i hi => same i (hi.imp_right And.left)),pool.cap,?_⟩
  intro w live
  have := pool.bounds live
  rw [same _ (by omega),same (5000000 + _) (by omega)]
  exact pool.exposed live

theorem Pool.store (pool : Pool m h f a) (lo : 5001 ≤ p) (hi : p < 3000000) (v : Nat) :
    Pool (Isa.upd m p v) h f a := pool.frame fun _ out => ite_eq_right (by omega)

theorem Pool.fresh (pool : Pool m h f a) (l : Link f w p) (tail : m p = 0)
    (miss : f (c :: w) = 0) (room : h + 5 ≤ 4310720) :
    Pool (allocate m p h c) (h+5) (put f (c :: w) h) a ∧ Below m (allocate m p h c) := by
  have := l.range pool.trie
  have := pool.trie.base
  refine ⟨⟨pool.trie.allocate l tail miss,room,?_⟩,fun _ lo hi => allocate.out (by omega) (by omega)⟩
  intro v live
  obtain ⟨used,id,key,root⟩ := pool.exposed live
  have := pool.bounds live
  have old : f v.reverse ≠ 0 := by rwa [used]
  rw [put_extends (p := h) miss old,
    allocate.out (i := a v + 3) (by omega) (by omega),
    allocate.out (i := 5000000 + a v) (by omega) (by omega)]
  exact ⟨used,id,key,root⟩

/-- Both writes preceding the token store at `emit_name`. -/
def mark (m : Mem) (p key : Nat) := Isa.upd (Isa.upd m (p+3) key) (5000000+p) 0

theorem Pool.mark (pool : Pool m h f a) (id : Identifier w) (live : f w.reverse ≠ 0) :
    let p := f w.reverse
    let b := put a w p
    let n := LogicParserGuest.mark m p (keywordKey w)
    Pool n h f b ∧ Extends a b ∧ Below m n ∧ b w ≠ 0 ∧ b w = p := by
  have bounds := pool.trie.bounds live
  have cap := pool.cap
  dsimp only
  refine ⟨⟨pool.trie.frame ?_,cap,?_⟩,?_,?_,put_same.symm ▸ live,put_same⟩
  · intro i out
    unfold LogicParserGuest.mark Isa.upd
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · intro v nz
    by_cases eq : v = w
    · subst v
      rw [put_same]
      exact ⟨rfl,id,by simp [LogicParserGuest.mark,Isa.upd]; omega,
        by simp [LogicParserGuest.mark,Isa.upd]⟩
    rw [put_other eq] at nz ⊢
    obtain ⟨used,vid,key,root⟩ := pool.exposed nz
    have := pool.bounds nz
    have ne : f w.reverse ≠ a v := by
      rw [← used]
      exact fun e => eq (List.reverse_inj.mp (pool.trie.inj live e)).symm
    refine ⟨used,vid,?_,?_⟩ <;> unfold LogicParserGuest.mark Isa.upd <;>
      rw [ite_eq_right (by omega),ite_eq_right (by omega)] <;> assumption
  · intro v nz
    by_cases eq : v = w
    · subst v; exact put_same.trans (pool.exposed nz).1
    exact put_other eq
  · intro i lo hi
    unfold LogicParserGuest.mark Isa.upd
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

/-- Token words already published are stable as new names are added. -/
theorem Extends.word (ext : Extends a b) {x : Raw} (live : x.Valid a) :
    x.Valid b ∧ x.word b = x.word a := by
  cases x with
  | bad => exact ⟨live,rfl⟩
  | good x =>
    cases x with
    | name w =>
      have eq : b w = a w := ext live
      exact ⟨by change b w ≠ 0; rw [eq]; exact live,eq⟩
    | _ => exact ⟨live,rfl⟩

end FormLang.Stage2.LogicParserGuest
