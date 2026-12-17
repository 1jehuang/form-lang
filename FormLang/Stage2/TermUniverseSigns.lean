import FormLang.Stage2.TermUniverseWindows

/-!
# Joint signs for scalar and positive codes

A positive observation records only the common inhabitant. Its product
case must nevertheless agree with *all* relevant shape probes, since a
comparable scalar product can inspect any of those. No rule uses a
negation of the inductively defined judgment.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded

open OrderedAlgebra

inductive Sign where
  | scalar (P : Prop)
  | pos

def Sign.holds : Sign → Prop
  | .scalar P => P
  | .pos => True

/-- `quant` allows tests outside the actual extension for an infinite
shape, but those extra tests cannot change the quantified answer. -/
inductive Signal : D → Sign → Prop where
  | atom (v) : Signal (bit v) (.scalar (v = true))
  | point : Signal (bit true) .pos
  | sort (n) : Signal (instanceD.univ n) .pos
  | imp {a b i Q} : Signal a i → (i.holds → ∀ x, Signal (app b x) (.scalar Q)) →
      Signal (pair a b) (.scalar (i.holds → Q))
  | quant {a b p} {Q : D → Prop} : Matches a p →
      (∀ x, p.tests x → Signal (app b x) (.scalar (Q x))) →
      ((∀ x, p.must x → Q x) → ∀ x, p.tests x → Q x) →
      Signal (pair a b) (.scalar (∀ x, p.must x → Q x))
  | pi {a b i} : Signal a i → (i.holds → Signal (app b (bit true)) .pos) →
      (∀ c p, Matches c p → Near a c → ∀ x, p.must x → Signal (app b x) .pos) →
      Signal (pair a b) .pos
  | join {x y i} : Signal x i → Signal y i → Signal (unionD x y) i

variable {a b x y : D} {i j : Sign} {p : Window} {n : Nat} {P Q : Prop}

/-- Extract a common input at which the two views of a product can be
compared. In the mixed case the upper domain bound suffices. -/
private theorem match_pair (h : Matches y p) (r : Near (pair a b) y) :
    ∃ c d u, Near a c ∧ Near b d ∧ Matches c u ∧
      ∃ x, u.must x ∧ ∃ t, Matches (app d x) t := by
  cases h with
  | high => exact False.elim (pair_not_sort r)
  | small sh =>
    cases sh with
    | prop => exact False.elim (pair_not_sort r)
    | @arr c d s t dom fam =>
      obtain ⟨args, funs⟩ := pair_near r
      exact ⟨c, d, .small s, args, funs, .small dom,
        _, ⟨s.table.stock.first, rfl⟩, .small t, .small (fam _)⟩
  | @maps c d u v _ dom fam =>
    obtain ⟨args, funs⟩ := pair_near r
    obtain ⟨z, hz⟩ := u.present
    exact ⟨c, d, u, args, funs, dom, z, hz, v, fam _ (Window.within hz)⟩

namespace Signal

/-- A sign seen at a recognized domain is a positive sign. -/
theorem positive (h : Signal x i) (k : Matches y p) (r : Near x y) : i = .pos := by
  induction h generalizing y p with
  | atom => exact False.elim (k.not_bit r)
  | point | sort | pi => rfl
  | imp _ _ ih ik =>
    obtain ⟨_, _, _, args, funs, sh, z, _, _, out⟩ := match_pair k r
    have e := ih sh args
    have pos := e.symm ▸ (show Sign.pos.holds from trivial)
    cases ik pos z out (near_app instanceD funs z)
  | quant sh _ _ ih =>
    obtain ⟨_, _, _, args, funs, dom, z, hz, _, out⟩ := match_pair k r
    cases sh.agree dom args
    cases ih z (Window.tested hz) out (near_app instanceD funs z)
  | join _ _ ih ik =>
    exact (Prime.near k.prime r.flip).elim (fun q => ih k q.flip) (fun q => ik k q.flip)

theorem holds (h : Signal x i) (k : Matches y p) (r : Near x y) : i.holds := by
  rw [h.positive k r]
  trivial

theorem not_sort (h : Signal x (.scalar P)) : ¬ Near x (instanceD.univ n) := by
  intro r
  cases n with
  | zero => cases h.positive (.small .prop) r
  | succ n => cases h.positive (.high n) r

private theorem join_right {z : D} (p : Prime x) (l : Near x y → i.holds = j.holds)
    (r : Near x z → i.holds = j.holds) (rel : Near x (unionD y z)) : i.holds = j.holds :=
  (p.near rel).elim l r

private theorem join_left {z : D}
    (ih : ∀ {u k}, Signal u k → Near x u → i.holds = k.holds)
    (ik : ∀ {u k}, Signal u k → Near y u → i.holds = k.holds)
    (k : Signal z j) (rel : Near (unionD x y) z) : i.holds = j.holds := by
  have via {u m} (p : Prime u) (hu : Signal u m) (e : Near (unionD x y) u) : i.holds = m.holds :=
    (p.near e.flip).elim (fun f => ih hu f.flip) (fun f => ik hu f.flip)
  induction k with
  | atom v => exact via (prime_bit v) (.atom v) rel
  | point => exact via (prime_bit true) .point rel
  | sort n => exact via (prime_sort n) (.sort n) rel
  | imp dom fam => exact via (prime_pair _ _) (.imp dom fam) rel
  | quant sh fam ok => exact via (prime_pair _ _) (.quant sh fam ok) rel
  | pi dom fam rest => exact via (prime_pair _ _) (.pi dom fam rest) rel
  | join u v iu _ =>
    rcases rel with le | le
    · exact ih (.join u v) (.inl (le_trans (into_union_left _ _) le))
    · exact iu (.inr (le_trans (into_union_left _ _) le))

private theorem constant_iff {R : D → Prop} (hp : P)
    (e : ∀ x, p.must x → Q = R x) : (P → Q) = (∀ x, p.must x → R x) := by
  obtain ⟨z, hz⟩ := p.present
  exact propext ⟨fun f x hx => (e x hx).mp (f hp), fun all _ => (e z hz).mpr (all z hz)⟩

/-- Agreement simultaneously shows that any scalar observation of a
positive type is true. This prevents a false self-quantification case
from entering through a different probe rule. -/
theorem agree (h : Signal x i) (k : Signal y j) (r : Near x y) : i.holds = j.holds := by
  induction h generalizing y j with
  | atom v =>
    induction k with
    | atom => cases bit_near r; rfl
    | point => cases bit_near r; exact propext ⟨fun _ => trivial, fun _ => rfl⟩
    | sort => exact False.elim (bit_not_sort r)
    | imp | quant | pi => exact False.elim (bit_not_pair r)
    | join _ _ l m => exact join_right (prime_bit _) l m r
  | point =>
    induction k with
    | atom => cases bit_near r; exact propext ⟨fun _ => rfl, fun _ => trivial⟩
    | point => rfl
    | sort => exact False.elim (bit_not_sort r)
    | imp | quant | pi => exact False.elim (bit_not_pair r)
    | join _ _ l m => exact join_right (prime_bit _) l m r
  | sort n =>
    cases n with
    | zero => cases k.positive (.small .prop) r.flip; rfl
    | succ n => cases k.positive (.high n) r.flip; rfl
  | imp h _ ih ik =>
    induction k with
    | atom | point => exact False.elim (bit_not_pair r.flip)
    | sort => exact False.elim (pair_not_sort r)
    | imp dom fam =>
      obtain ⟨args, funs⟩ := pair_near r
      have e := ih dom args
      exact propext ⟨fun f hp => (ik (e.mpr hp) K (fam hp K) (near_app instanceD funs _)).mp
        (f (e.mpr hp)), fun f hp => (ik hp K (fam (e.mp hp) K) (near_app instanceD funs _)).mpr
          (f (e.mp hp))⟩
    | quant sh fam _ =>
      obtain ⟨args, funs⟩ := pair_near r
      have hp := h.holds sh args
      exact constant_iff hp fun x hx => ik hp x (fam x (Window.tested hx)) (near_app instanceD funs _)
    | pi dom top _ =>
      obtain ⟨args, funs⟩ := pair_near r
      exact propext ⟨fun _ => trivial, fun _ hp =>
        (ik hp _ (top ((ih dom args).mp hp)) (near_app instanceD funs _)).mpr trivial⟩
    | join _ _ l m => exact join_right (prime_pair _ _) l m r
  | quant sh _ _ ih =>
    induction k with
    | atom | point => exact False.elim (bit_not_pair r.flip)
    | sort => exact False.elim (pair_not_sort r)
    | imp dom fam =>
      obtain ⟨args, funs⟩ := pair_near r
      have hp := dom.holds sh args.flip
      symm
      exact constant_iff hp fun x hx =>
        (ih x (Window.tested hx) (fam hp x) (near_app instanceD funs _)).symm
    | quant sh' fam _ =>
      obtain ⟨args, funs⟩ := pair_near r
      cases sh.agree sh' args
      have e := fun x hx => ih x (Window.tested hx) (fam x (Window.tested hx)) (near_app instanceD funs _)
      exact propext ⟨fun f x hx => (e x hx).mp (f x hx), fun f x hx => (e x hx).mpr (f x hx)⟩
    | pi _ _ rest =>
      obtain ⟨args, funs⟩ := pair_near r
      exact propext ⟨fun _ => trivial, fun _ x hx =>
        (ih x (Window.tested hx) (rest _ _ sh args.flip x hx) (near_app instanceD funs _)).mpr trivial⟩
    | join _ _ l m => exact join_right (prime_pair _ _) l m r
  | pi _ _ _ ih ik il =>
    induction k with
    | atom | point => exact False.elim (bit_not_pair r.flip)
    | sort => exact False.elim (pair_not_sort r)
    | imp dom fam =>
      obtain ⟨args, funs⟩ := pair_near r
      exact propext ⟨fun _ hp =>
        (ik ((ih dom args).mpr hp) (fam hp (bit true)) (near_app instanceD funs _)).mp trivial,
        fun _ => trivial⟩
    | quant sh fam _ =>
      obtain ⟨args, funs⟩ := pair_near r
      exact propext ⟨fun _ x hx =>
        (il _ _ sh args x hx (fam x (Window.tested hx)) (near_app instanceD funs _)).mp trivial,
        fun _ => trivial⟩
    | pi => rfl
    | join _ _ l m => exact join_right (prime_pair _ _) l m r
  | join _ _ ih ik => exact join_left ih ik k r

end Signal
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded
