import FormLang.Stage2.TermAlgebra

/-!
# Reflecting the order of both components under application

The ordinary Church pair is injective but its result can have any color.
We need room for distinguished truth and universe codes even after forming
unions. Keep just one output test of the pair, marked with color 2. This
still tests *every* observation of either argument, since the continuation
can select a component, test it, and return the selected output color.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered

variable {x y a b c d : D} {t : Token}

theorem le_refl (x : D) : x ≤ x := fun h => h

theorem le_trans {z : D} (h : x ≤ y) (k : y ≤ z) : x ≤ z := fun hx => k (h hx)

theorem le_antisymm (h : x ≤ y) (k : y ≤ x) : x = y := D.ext fun _ => ⟨fun hx => h hx,fun hy => k hy⟩

theorem mono_left (h : x ≤ y) (d : D) : app x d ≤ app y d :=
  fun ⟨a,f,p⟩ => ⟨a,h f,p⟩

theorem mono_right (d : D) (h : x ≤ y) : app d x ≤ app d y :=
  fun ⟨a,f,p⟩ => ⟨a,f,p.mono h⟩

def test (t : Token) (x : D) : D where
  has u := u.color = 2 ∧ x.has t
  closed h e := ⟨h.color_eq.symm.trans e.1,e.2⟩

theorem continuous {F : D → D} (f : Continuous F) (t : Token) :
    Continuous (fun x => test t (F x)) := by
  intro x u good
  obtain ⟨l,m,ok⟩ := f x t good.2
  exact ⟨l,m,fun y h => ⟨good.1,ok y h⟩⟩

def result (a b k : D) := test (.atom 2) (app (app k a) b)

def pairing := lam fun a => lam fun b => lam (result a b)

def pair (a b : D) := app (app pairing a) b

theorem pair_eq (a b : D) : pair a b = lam (result a b) := by
  unfold pair pairing
  rw [app_lam,app_lam]
  · exact .lam fun f => continuous (.app (.const (app f a)) .id) _
  · exact .lam fun x => .lam fun f => continuous (.app (.app (.const f) .id) (.const x)) _

theorem projected (a b k : D) : (app (pair a b) k).has (.atom 2) ↔
    (app (app k a) b).has (.atom 2) := by
  rw [pair_eq,app_lam (F := result a b) (continuous (.app (.app .id (.const a)) (.const b)) _)]
  exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

theorem pair_le (h : pair a b ≤ pair c d) : a ≤ c ∧ b ≤ d := by
  have observe (k : D) (hit : (app (app k a) b).has (.atom 2)) :
      (app (app k c) d).has (.atom 2) :=
    (projected ..).mp (mono_left h k ((projected ..).mpr hit))
  constructor
  · intro t hit
    specialize observe (lam fun x => app K (test t x))
    rw [app_lam (.app (.const K) (continuous .id t)),appK,
      app_lam (.app (.const K) (continuous .id t)),appK] at observe
    exact (observe ⟨rfl,hit⟩).2
  · intro t hit
    specialize observe (app K (lam (test t)))
    rw [appK, appK,app_lam (continuous .id t),app_lam (continuous .id t)] at observe
    exact (observe ⟨rfl,hit⟩).2

theorem pair_color (h : (pair a b).has t) : t.color = 2 := by
  rw [pair_eq] at h
  obtain ⟨_,_,obs⟩ := h
  have eq : t.result.color = 2 := obs.1
  cases t <;> exact eq

theorem pair_hit (a b : D) : ∃ t, (pair a b).has t := by
  have hit : (app (pair a b) (tag 2)).has (.atom 2) := by
    rw [projected,app_tag,app_tag]; rfl
  obtain ⟨_,ok,_⟩ := hit
  exact ⟨_,ok⟩

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered
