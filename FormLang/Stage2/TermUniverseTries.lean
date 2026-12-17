import FormLang.Stage2.TermUniverseCardinals

/-!
# A universe of labels from plain cardinal bounds

A label is a language of finite paths. The alphabet at level `i` uses
letters from the bounds through `i`. A pair occupies disjoint branches,
and a small set is stored at distinct sibling branches, each marked even
when its subtree is empty. Picking the *least* cut admitting the index set
makes this one packing operation valid at every level simultaneously.

No bound on all subsets of the label type is needed. The successor cut
contains the alphabet, then the paths (via their graphs), then all the
languages over that alphabet.
-/
namespace FormLang.Stage2.TermKernel.CardinalCuts

universe u
noncomputable section

variable (C : CardinalCuts.{u})

abbrev Letter := Sigma C.cap
abbrev Tree := List C.Letter → Prop

def low (i : Nat) (x : C.Tree) := ∀ p, x p → ∀ t ∈ p, t.1 ≤ i

def bounded (i : Nat) (X : C.Tree → Prop) :=
  C.small i (Subtype X) ∧ ∀ x, X x → C.low i x

def digit (n : Nat) : C.Letter := ⟨0, Classical.choose C.infinite n⟩

def tag (n : Nat) : C.Tree := fun p => p = [C.digit n]

def pair (x y : C.Tree) : C.Tree
  | [] => True
  | t :: ts => (t = C.digit 0 ∧ x ts) ∨ (t = C.digit 1 ∧ y ts)

private theorem first_level {P : Nat → Prop} (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i, hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ j, j < i ∧ P j
    · obtain ⟨j, lt, hj⟩ := earlier
      exact ih j lt hj
    · exact ⟨i, hi, fun j hj => Nat.le_of_not_gt (fun lt => earlier ⟨j, lt, hj⟩)⟩

def Indexing {A : Type u} (f : A → C.Letter) :=
  Function.Injective f ∧ ∀ i, C.small i A → ∀ a, (f a).1 ≤ i

def index (A : Type u) : A → C.Letter := by
  classical
  exact if h : ∃ f : A → C.Letter, C.Indexing f then Classical.choose h else fun _ => C.digit 0

/-- The singleton path `[t]` signals the presence of a branch, separately
from all the paths `[t, 0] ++ p` describing the label at that branch. -/
def pack (X : C.Tree → Prop) : C.Tree
  | [] => False
  | t :: r => ∃ a : Subtype X, C.index _ a = t ∧
      (r = [] ∨ ∃ p, r = C.digit 0 :: p ∧ a.val p)

variable {C} {i j : Nat} {x y z w : C.Tree} {X Y : C.Tree → Prop}

theorem digit_inj (e : C.digit i = C.digit j) : i = j :=
  Classical.choose_spec C.infinite (eq_of_heq (Sigma.mk.inj e).2)

theorem tag_inj (e : C.tag i = C.tag j) : i = j := by
  have h : C.tag j [C.digit i] := e ▸ (show C.tag i [C.digit i] from rfl)
  exact digit_inj (List.cons.inj h).1

theorem pair_inj (e : C.pair x y = C.pair z w) : x = z ∧ y = w := by
  have ne : C.digit 0 ≠ C.digit 1 := fun h => Nat.zero_ne_one (digit_inj h)
  constructor
  · funext p
    simpa [pair, ne] using congrFun e (C.digit 0 :: p)
  · funext p
    simpa [pair, Ne.symm ne] using congrFun e (C.digit 1 :: p)

theorem pair_ne_tag (x y : C.Tree) (i : Nat) : C.pair x y ≠ C.tag i := by
  intro e
  have bad : C.tag i [] := e ▸ (show C.pair x y [] from trivial)
  cases bad

theorem low_tag (C : CardinalCuts.{u}) (i n : Nat) : C.low i (C.tag n) := by
  rintro _ rfl t ht
  cases List.mem_singleton.mp ht
  exact Nat.zero_le _

theorem low_pair (hx : C.low i x) (hy : C.low i y) : C.low i (C.pair x y) := by
  rintro (_ | ⟨t,p⟩) hit s hs
  · cases hs
  rcases hit with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases List.mem_cons.mp hs with rfl | tail
    · exact Nat.zero_le _
    · exact hx _ h _ tail
  · rcases List.mem_cons.mp hs with rfl | tail
    · exact Nat.zero_le _
    · exact hy _ h _ tail

theorem index_ok {A : Type u} (h : C.small i A) : C.Indexing (C.index A) := by
  have candidate : ∃ f : A → C.Letter, C.Indexing f := by
    obtain ⟨n, hn, least⟩ := first_level (P := fun n => C.small n A) ⟨i,h⟩
    obtain ⟨f, hf⟩ := C.upper hn
    exact ⟨fun a => ⟨n, f a⟩, fun _ _ e => hf (eq_of_heq (Sigma.mk.inj e).2),
      fun j hj _ => least j hj⟩
  rw [index, dite_eq_left candidate]
  exact Classical.choose_spec candidate

private theorem pack_hit (a : Subtype X) (p : List C.Letter) (hit : a.val p) :
    C.pack X (C.index _ a :: C.digit 0 :: p) := ⟨a, rfl, .inr ⟨_, rfl, hit⟩⟩

private theorem pack_read (h : C.bounded i X) (a : Subtype X) (p : List C.Letter)
    (hit : C.pack X (C.index _ a :: C.digit 0 :: p)) : a.val p := by
  obtain ⟨b, e, empty | ⟨q, eq, ok⟩⟩ := hit
  · cases empty
  cases (index_ok h.1).1 e
  cases eq
  exact ok

private theorem pack_sub (h : C.bounded i X) (k : C.bounded j Y) (e : C.pack X = C.pack Y)
    (x : C.Tree) (hx : X x) : Y x := by
  let a : Subtype X := ⟨x,hx⟩
  have mark : C.pack X [C.index _ a] := ⟨a, rfl, .inl rfl⟩
  rw [e] at mark
  obtain ⟨b, eq, _⟩ := mark
  have same : a.val = b.val := by
    funext p
    apply propext
    constructor
    · intro hp
      apply pack_read k b p
      rw [eq, ← e]
      exact pack_hit a p hp
    · intro hp
      apply pack_read h a p
      rw [← eq, e]
      exact pack_hit b p hp
  exact (congrArg Y same).mpr b.property

theorem pack_inj (h : C.bounded i X) (k : C.bounded j Y) (e : C.pack X = C.pack Y) : X = Y := by
  funext x
  exact propext ⟨pack_sub h k e x, pack_sub k h e.symm x⟩

theorem low_pack (h : C.bounded i X) : C.low i (C.pack X) := by
  rintro (_ | ⟨t,p⟩) hit s hs
  · cases hs
  obtain ⟨a, rfl, rest⟩ := hit
  rcases List.mem_cons.mp hs with rfl | tail
  · exact (index_ok h.1).2 i h.1 a
  rcases rest with rfl | ⟨q,rfl,ok⟩
  · cases tail
  rcases List.mem_cons.mp tail with rfl | inside
  · exact Nat.zero_le _
  · exact h.2 _ a.2 q ok s inside

theorem low_raise (h : C.low i x) : C.low (i+1) x :=
  fun p hp t ht => Nat.le.step (h p hp t ht)

theorem bounded_sub (h : C.bounded i X) (k : ∀ x, Y x → X x) : C.bounded i Y := by
  refine ⟨C.down (fun y : Subtype Y => ⟨y.1, k _ y.2⟩) ?_ h.1, fun y hy => h.2 y (k y hy)⟩
  exact fun _ _ e => Subtype.ext (congrArg (fun a : Subtype X => a.val) e)

theorem bounded_single (h : C.low i x) : C.bounded i (fun y => y = x) := by
  refine ⟨C.image (C.raise C.one (Nat.zero_le i)) (fun _ => x) _ ?_, ?_⟩
  · rintro _ rfl
    exact ⟨PUnit.unit, rfl⟩
  · rintro _ rfl
    exact h

theorem bounded_sum {Y : C.Tree → C.Tree → Prop} (h : C.bounded i X)
    (k : ∀ x, X x → C.bounded i (Y x)) :
    C.bounded i (fun z => ∃ x y, X x ∧ Y x y ∧ z = C.pair x y) := by
  refine ⟨C.image (C.sum (B := fun x : Subtype X => Subtype (Y x.1)) h.1
    (fun x => (k x.1 x.2).1)) (fun p => C.pair p.1.1 p.2.1) _ ?_, ?_⟩
  · rintro _ ⟨x, y, hx, hy, rfl⟩
    exact ⟨⟨⟨x,hx⟩, ⟨y,hy⟩⟩, rfl⟩
  · rintro _ ⟨x, y, hx, hy, rfl⟩
    exact low_pair (h.2 x hx) ((k x hx).2 y hy)

theorem bounded_power (h : C.bounded i X) : C.bounded i (fun z => ∃ Y : C.Tree → Prop,
    (∀ x, Y x → X x) ∧ z = C.pack Y) := by
  let lift (P : Subtype X → Prop) (x : C.Tree) := ∃ hx, P ⟨x,hx⟩
  refine ⟨C.image (C.power h.1) (fun P => C.pack (lift P)) _ ?_, ?_⟩
  · rintro _ ⟨Y, sub, rfl⟩
    refine ⟨fun x => Y x.val, congrArg C.pack ?_⟩
    funext x
    exact propext ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨sub x hy, hy⟩⟩
  · rintro _ ⟨Y, sub, rfl⟩
    exact low_pack (bounded_sub h sub)

variable (C)

abbrev Alphabet (i : Nat) := {t : C.Letter // t.1 ≤ i}
abbrev Path (i : Nat) := {p : List C.Letter // ∀ t ∈ p, t.1 ≤ i}

theorem small_alphabet (i : Nat) : C.small (i+1) (C.Alphabet i) := by
  let N := {n : ULift.{u} Nat // n.down ≤ i}
  have small : C.small (i+1) N := C.down (fun n : N => n.val)
    (fun _ _ e => Subtype.ext e) (C.natural i)
  apply C.down (fun t : C.Alphabet i =>
    (⟨⟨⟨t.1.1⟩, t.2⟩, t.1.2⟩ : Σ n : N, C.cap n.1.down)) _
    (C.sum small fun n => C.raise (C.next n.1.down) (Nat.succ_le_succ n.2))
  rintro ⟨⟨n,x⟩, h⟩ ⟨⟨m,y⟩, k⟩ e
  cases e
  rfl

theorem small_path (i : Nat) : C.small (i+1) (C.Path i) := by
  let trace (p : C.Path i) (q : ULift.{u} Nat × C.Alphabet i) := p.1[q.1.down]? = some q.2.1
  apply C.down trace _ (C.power (C.prod (C.natural i) (C.small_alphabet i)))
  intro p q e
  apply Subtype.ext
  apply List.ext_getElem?
  intro n
  cases hp : p.1[n]? with
  | some t =>
    let a : C.Alphabet i := ⟨t, p.2 _ (List.mem_of_getElem? hp)⟩
    exact ((congrFun e (⟨n⟩,a)).mp hp).symm
  | none =>
    cases hq : q.1[n]? with
    | none => rfl
    | some t =>
      let a : C.Alphabet i := ⟨t, q.2 _ (List.mem_of_getElem? hq)⟩
      exact hp.symm.trans ((congrFun e (⟨n⟩,a)).mpr hq)

theorem bounded_levels (i : Nat) : C.bounded (i+1) (C.low i) := by
  refine ⟨C.down (fun x : Subtype (C.low i) => fun p : C.Path i => x.1 p.1) ?_
    (C.power (C.small_path i)), fun _ hx => low_raise hx⟩
  intro x y e
  apply Subtype.ext
  funext p
  exact propext ⟨fun hx => (congrFun e ⟨p, x.2 p hx⟩).mp hx,
    fun hy => (congrFun e ⟨p, y.2 p hy⟩).mpr hy⟩

/-- All structural assumptions on the representation of labels have
now been discharged. Only the cardinal cuts remain. -/
def sizes : Sizes C.Tree where
  low := C.low
  small := C.bounded
  tag := C.tag
  pair := C.pair
  pack := C.pack
  tag_inj := tag_inj
  pair_inj := pair_inj
  pair_ne_tag := pair_ne_tag
  pack_inj := pack_inj
  low_tag := C.low_tag
  low_pair := low_pair
  low_pack := low_pack
  low_raise := low_raise
  small_raise h := ⟨C.raise h.1 (Nat.le_succ _), fun _ hx => low_raise (h.2 _ hx)⟩
  small_low h hx := h.2 _ hx
  small_levels := C.bounded_levels
  small_single := bounded_single
  small_sub := bounded_sub
  small_sum := bounded_sum
  small_power := bounded_power

theorem sizes_iff : (∃ V : Type u, Nonempty (Sizes V)) ↔ Nonempty CardinalCuts.{u} :=
  ⟨fun ⟨_, ⟨H⟩⟩ => ⟨H.cuts⟩, fun ⟨K⟩ => ⟨_, ⟨K.sizes⟩⟩⟩

end
end FormLang.Stage2.TermKernel.CardinalCuts
