import FormLang.Stage2.TermParserGuestContracts

/-!
The identifier trie of `bootstrap/parse.form`. The public table indexes
ordinary (not reversed or hashed) spellings. Internally the empty prefix
names the root word and a zero address means an absent edge. `Siblings`
describes just the actual linked records, including their order: the most
recently allocated child is the *first* record consulted.
-/
namespace FormLang.Stage2.TermParserGuest
open TermSource (Bytes)

/-- A finite physical list and its character-to-address map. Offset 0
and offset 3 are independent of sibling traversal. -/
inductive Siblings (m : Mem) (h : Nat) : Nat → (Nat → Nat) → Prop where
  | nil : Siblings m h 0 (fun _ => 0)
  | cons {q tail} : 4700004 ≤ q → q + 4 ≤ h → q % 4 = 0 →
      Siblings m h (m (q+1)) tail → Siblings m h q (Isa.upd tail (m (q+2)) q)

structure Trie (m : Mem) (h : Nat) (a : Table) : Prop where
  base : 4700004 ≤ h
  limit : h ≤ 8000000
  aligned : h % 4 = 0
  root : a.addr [] = 4700000
  known : ∀ {w}, a.addr w ≠ 0 → w = [] ∨ a.valid w
  before : ∀ {w}, a.valid w → a.addr w + 4 ≤ h ∧ a.addr w % 4 = 0
  parent : ∀ {w c}, a.valid (w ++ [c]) → a.addr w ≠ 0
  zero : ∀ {w}, a.valid w → m (a.addr w + 3) = 0
  links : ∀ {w}, a.addr w ≠ 0 → Siblings m h (m (a.addr w)) (fun c => a.addr (w ++ [c]))

def emptyTable : Table where
  addr := fun w => if w = [] then 4700000 else 0
  valid := fun _ => False
  bounds := fun bad => bad.elim
  inj := fun bad => bad.elim

variable {m m' : Mem} {a : Table} {h h' q : Nat} {w v : Bytes} {f : Nat → Nat}

theorem Trie.initial (root : m 4700000 = 0) : Trie m 4700004 emptyTable := by
  have known : ∀ {w}, emptyTable.addr w ≠ 0 → w = [] := by
    intro w live
    by_cases eq : w = []
    · exact eq
    exact (live (ite_eq_right eq)).elim
  refine ⟨by decide,by decide,by decide,rfl,fun nz => .inl (known nz),
    fun bad => False.elim bad,fun bad => False.elim bad,fun bad => False.elim bad,?_⟩
  intro w nz
  rw [known nz,show emptyTable.addr [] = 4700000 by rfl,root]
  exact .nil

theorem Trie.node (t : Trie m h a) (live : a.addr w ≠ 0) :
    4700000 ≤ a.addr w ∧ a.addr w + 4 ≤ h ∧ a.addr w % 4 = 0 := by
  rcases t.known live with rfl | ok
  · rw [t.root]; exact ⟨by decide,t.base,by decide⟩
  exact ⟨Nat.le_trans (by decide) (a.bounds ok).1,t.before ok⟩

theorem Trie.valid (t : Trie m h a) {c} (live : a.addr (w ++ [c]) ≠ 0) :
    a.valid (w ++ [c]) := (t.known live).resolve_left (by simp)

theorem Trie.unique (t : Trie m h a) (x : a.addr w ≠ 0) (y : a.addr v ≠ 0)
    (eq : a.addr w = a.addr v) : w = v := by
  rcases t.known x with rfl | ok <;> rcases t.known y with rfl | good
  · rfl
  · rw [t.root] at eq; have := a.bounds good; omega
  · rw [t.root] at eq; have := a.bounds ok; omega
  · exact a.inj ok good eq

theorem Siblings.frame (xs : Siblings m h q f) (grow : h ≤ h')
    (same : ∀ i, 4700004 ≤ i → i < h → i % 4 ≠ 0 → m' i = m i) : Siblings m' h' q f := by
  induction xs with
  | nil => exact .nil
  | @cons q tail lo hi aligned _ ih =>
    rw [← same (q+2) (by omega) (by omega) (by omega)]
    refine .cons lo (Nat.le_trans hi grow) aligned ?_
    rw [same (q+1) (by omega) (by omega) (by omega)]
    exact ih

/-- Token stores, reflection flags and the source buffer all lie outside
this interval. In particular no initialized RAM is needed above `h`. -/
theorem Trie.frame (t : Trie m h a)
    (same : ∀ i, 4700000 ≤ i → i < 8000000 → m' i = m i) : Trie m' h a := by
  refine ⟨t.base,t.limit,t.aligned,t.root,t.known,t.before,t.parent,?_,?_⟩
  · intro w live
    have := a.bounds live
    rw [same _ (by omega) this.2,t.zero live]
  · intro w nz
    have := t.node nz
    have := t.limit
    rw [same _ (by omega) (by omega)]
    exact (t.links nz).frame (Nat.le_refl _) fun i lo hi _ => same i (by omega) (by omega)

end FormLang.Stage2.TermParserGuest
