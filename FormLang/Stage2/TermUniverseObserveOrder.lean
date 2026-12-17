import FormLang.Stage2.TermUniverseObserve

/-!
# Coherence of higher-order probes

Comparison of neutral spines is simultaneous with comparison of type
codes and of values at an arbitrary semantic type. In particular the
function case compares the contents of the two tables, not merely their
domains. The product case uses a probe for each abstract element, which
need not be a finite list or a simple type.
-/
namespace FormLang.Stage2.TermKernel.Sizes

universe u
variable {V R : Type u} [LE R] (H : Sizes V) (L : NeutralOrder R (Label V))

def Coherent : Claim R V → Prop
  | .code a A => ∀ {b B}, H.Code L b B → a ≤ b → A = B
  | .read A r v => ∀ {s w}, H.Read L A s w → r ≤ s → v = w
  | .trace T z xs A v => ∀ {ys B w}, H.Trace L T z ys B w → SpineLE xs ys → A = B ∧ v = w

variable {H L} {A B v w : V} {a b r s : R} {xs ys : List R}

private theorem lengths (h : SpineLE xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem last_le (h : SpineLE (xs ++ [r]) (ys ++ [s])) : SpineLE xs ys ∧ r ≤ s := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => cases h with | cons le => exact ⟨.nil, le⟩
    | cons => have := lengths h; simp at this
  | cons x xs ih =>
    cases ys with
    | nil => have := lengths h; simp at this
    | cons y ys =>
      cases h with
      | cons le tail => exact ⟨.cons le (ih tail).1, (ih tail).2⟩

private theorem compared_pair (h : SpineLE [a,b] xs) : ∃ c d, xs = [c,d] ∧ a ≤ c ∧ b ≤ d := by
  cases h with
  | cons ac h => cases h with | cons bd h => cases h; exact ⟨_, _, rfl, ac, bd⟩

theorem Observe.coherent {c} (h : H.Observe L c) : H.Coherent L c := by
  induction h with
  | sort n =>
    intro b B other le
    obtain ⟨_, root, cmp⟩ := L.spine_prime (i := .sort n) (xs := []) (code_cover other) le
    cases cmp
    exact Eq.symm root
  | @product a b A B _ _ ih ik =>
    intro y C other le
    obtain ⟨_, root, cmp⟩ := L.spine_prime (i := .pi) (xs := [a,b]) (code_cover other) le
    obtain ⟨_, _, rfl, ac, bd⟩ := compared_pair cmp
    obtain ⟨D, E, dom, fam, rfl⟩ := root
    cases ih dom ac
    exact pi_congr fun x hx => ik x hx (fam x hx) (L.app_mono bd (L.refl _))
  | @neutral T z xs _ _ _ ih =>
    intro b B other le
    obtain ⟨_, root, cmp⟩ := L.spine_prime (i := .probe T z) (xs := xs) (code_cover other) le
    obtain ⟨_, trace⟩ := root
    exact (ih trace cmp).2
  | join _ _ ih _ =>
    intro b B other le
    exact ih other (L.trans (L.le_join_left _ _) le)
  | full =>
    intro s w other _
    exact (read_unit other rfl).symm
  | ranked _ _ ih =>
    intro s w other le
    exact ih (read_univ other rfl) le
  | function fit val _ ih =>
    intro s w other le
    obtain ⟨val', all⟩ := read_arrow other fit rfl
    exact fit.ext val val' fun x hx => ih x hx (all x hx) (L.app_mono le (L.refl _))
  | start =>
    intro ys B w other le
    cases other with
    | start => exact ⟨rfl, rfl⟩
    | apply => have := lengths le; simp at this
  | @apply _ _ _ _ _ _ _ _ fit hv _ _ ih ik =>
    intro ys C w other le
    cases other with
    | start => have := lengths le; simp at this
    | apply fit' _ arg value =>
      obtain ⟨pre, last⟩ := last_le le
      obtain ⟨eq, rfl⟩ := ih arg pre
      cases arrow_dom eq
      cases ik value last
      exact ⟨fit.arrow_inj fit' eq hv, rfl⟩

theorem Code.compare (h : H.Code L a A) (k : H.Code L b B) (le : a ≤ b) : A = B :=
  Observe.coherent h k le

theorem Read.compare (h : H.Read L A r v) (k : H.Read L A s w) (le : r ≤ s) : v = w :=
  Observe.coherent h k le

end FormLang.Stage2.TermKernel.Sizes
