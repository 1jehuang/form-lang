import FormLang.Core

/-!
# Interference as an explicit input

Other tenants, interrupts and shared caches are modelled as an interference
stream `ι : Nat → E` that the program does not control. The interface threads a
position in the stream through its state, so every cost theorem is a function
of the interference. Worst-case bounds quantify over every stream; isolation is
the statement that cost does not depend on it at all.
-/

namespace FormLang
variable {R : Type}

/-- An interface whose steps also observe interference. -/
structure IfaceE (R E : Type) where
  Op : Type
  St : Type
  step : Op → E → St → St × Cost R

/-- Fix an interference stream: state carries the stream position. -/
def IfaceE.under {E : Type} (J : IfaceE R E) (ι : Nat → E) : Iface R where
  Op := J.Op
  St := J.St × Nat
  step o st := let r := J.step o (ι st.2) st.1; ((r.1, st.2 + 1), r.2)

variable {E : Type} (J : IfaceE R E)

/-- Worst-case bound: holds for every interference stream. -/
def WorstCase (P : Prog J.Op (J.St × Nat)) (b : J.St → Cost R) : Prop :=
  ∀ ι s, cost (J.under ι) P (s, 0) ≤ b s

/-- Isolation: operations' costs and effects do not depend on interference. -/
def Isolated : Prop := ∀ o e e' s, J.step o e s = J.step o e' s

/-- **Isolation makes cost interference-free**: every program has the same
cost and effect under every interference stream. -/
theorem isolated_exec (h : Isolated J) (ι ι' : Nat → E) :
    ∀ (P : Prog J.Op (J.St × Nat)) st,
      exec (J.under ι).step P st = exec (J.under ι').step P st := by
  have hs : (J.under ι).step = (J.under ι').step := by
    funext o st
    show (let r := J.step o (ι st.2) st.1; ((r.1, st.2 + 1), r.2)) =
      (let r := J.step o (ι' st.2) st.1; ((r.1, st.2 + 1), r.2))
    rw [h o (ι st.2) (ι' st.2)]
  intro P st; rw [hs]; rfl

theorem isolated_cost (h : Isolated J) (ι ι' : Nat → E) (P : Prog J.Op (J.St × Nat))
    (st : J.St × Nat) : cost (J.under ι) P st = cost (J.under ι') P st :=
  congrArg Prod.snd (isolated_exec J h ι ι' P st)

end FormLang
