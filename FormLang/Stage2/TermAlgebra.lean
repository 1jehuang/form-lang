import FormLang.Stage2.TermAlgebraCombinators
import FormLang.Stage2.TermUniverseBase

/-!
# A concrete separated extensional combinatory algebra

The universe codes and the two distinguished proposition codes are distinct
constant functions. The product constructor is Church pairing, so projections
recover its two arguments and a constant selector distinguishes it from each
tag. These are equations and inequalities of realizers. No interpretation of
membership, truth, or well-formed codes is assumed or supplied here.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra

/-- Accept exactly the observations that have the indicated output color. -/
def tag (n : Nat) : D where
  has t := t.color = n
  closed h hs := h.color_eq.symm.trans hs

theorem tag_inj {i j : Nat} (h : tag i = tag j) : i = j := by
  have obs : (tag j).has (.atom i) := by rw [← h]; rfl
  exact obs

theorem app_tag (i : Nat) (x : D) : app (tag i) x = tag i := by
  apply D.ext
  intro t
  constructor
  · exact fun ⟨_, h, _⟩ => h
  · exact fun ht => ⟨[], ht, fun _ h => nomatch h⟩

/-- The constructor is itself represented, not merely an operation on D. -/
def prodCode : D := lam fun a => lam fun b => lam fun k => app (app k a) b

theorem app_prod (a b k : D) : app (app (app prodCode a) b) k = app (app k a) b := by
  unfold prodCode
  rw [app_lam, app_lam, app_lam]
  · exact .app (.app .id (.const a)) (.const b)
  · exact .lam fun f => .app (.const (app f a)) .id
  · exact .lam fun x => .lam fun f => .app (.app (.const f) .id) (.const x)

theorem prod_inj {a b c d : D} (h : app (app prodCode a) b = app (app prodCode c) d) :
    a = c ∧ b = d := by
  have fst := congrArg (app · K) h
  have snd := congrArg (app · (app K (lam fun x => x))) h
  rw [app_prod, app_prod, appK, appK] at fst snd
  rw [app_lam .id, app_lam .id] at snd
  exact ⟨fst, snd⟩

theorem prod_ne_tag (a b : D) (i : Nat) : app (app prodCode a) b ≠ tag i := by
  intro h
  have eq := congrArg (app · (app K (app K (tag (i+1))))) h
  rw [app_prod, appK, appK, app_tag] at eq
  exact Nat.succ_ne_self i (tag_inj eq)

/-- A closed witness for the computational premises of the universe construction. -/
def algebra : SeparatedAlgebra D where
  app := app
  K := K
  S := S
  appK := appK
  appS := appS
  extensional := extensional
  univ i := tag (i+2)
  bot := tag 0
  top := tag 1
  prodCode := prodCode
  univ_inj h := Nat.succ.inj (Nat.succ.inj (tag_inj h))
  prod_inj := prod_inj
  bot_ne_top h := Nat.zero_ne_one (tag_inj h)
  univ_ne_bot _ h := Nat.succ_ne_zero _ (tag_inj h)
  univ_ne_top _ h := Nat.succ_ne_zero _ (Nat.succ.inj (tag_inj h))
  prod_ne_bot a b := prod_ne_tag a b 0
  prod_ne_top a b := prod_ne_tag a b 1
  prod_ne_univ a b i := prod_ne_tag a b (i+2)

end FormLang.Stage2.TermKernel.TermAlgebra
