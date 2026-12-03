import FormLang.Core

/-!
# Layers: implementing one interface on another, with exact cost refinement

An implementation of interface `I` on a lower interface `L` gives
* an abstraction function from lower states to upper states, and
* for each upper operation, a program over `L`,

such that each implementation program *simulates* its operation exactly: it
reaches a state that abstracts to the operation's next state, and it consumes
exactly the resource vector the operation's cost model states.

Consequences proven here:
* `compile_sim`: every upper program, compiled down, has exactly the cost and
  effect the upper cost model predicts. Callers can reason against the model
  and never read the implementation.
* `Impl.comp`: layers stack, and the stacked implementation is again exact.
-/

namespace FormLang

variable {R : Type}

/-- `g` (on concrete states) simulates `f` (on abstract states) exactly, under `abs`. -/
def Sim {S T : Type} (abs : T → S) (g : T → T × Cost R) (f : S → S × Cost R) : Prop :=
  ∀ t, abs (g t).1 = (f (abs t)).1 ∧ (g t).2 = (f (abs t)).2

section
variable {S T : Type} {abs : T → S}

theorem sim_seq {g1 g2 : T → T × Cost R} {f1 f2 : S → S × Cost R}
    (h1 : Sim abs g1 f1) (h2 : Sim abs g2 f2) : Sim abs (seqC g1 g2) (seqC f1 f2) := by
  intro t
  obtain ⟨a1, a2⟩ := h1 t
  obtain ⟨b1, b2⟩ := h2 (g1 t).1
  simp only [seqC]
  rw [b1, b2, a1, a2]
  exact ⟨rfl, rfl⟩

theorem sim_iter {g : T → T × Cost R} {f : S → S × Cost R} (h : Sim abs g f) :
    ∀ n, Sim abs (iterC g n) (iterC f n)
  | 0 => fun _ => ⟨rfl, rfl⟩
  | n + 1 => sim_seq h (sim_iter h n)

theorem sim_trans {U : Type} {beta : U → T} {g : U → U × Cost R} {h : T → T × Cost R}
    {f : S → S × Cost R} (hB : Sim beta g h) (hA : Sim abs h f) :
    Sim (fun u => abs (beta u)) g f := by
  intro u
  obtain ⟨b1, b2⟩ := hB u
  obtain ⟨a1, a2⟩ := hA (beta u)
  exact ⟨by show abs (beta (g u).1) = _; rw [b1, a1], by rw [b2, a2]⟩
end

/-- An exact implementation of interface `I` on top of interface `L`. -/
structure Impl (I L : Iface R) where
  abs : L.St → I.St
  code : I.Op → Prog L.Op L.St
  exact : ∀ o, Sim abs (exec L.step (code o)) (I.step o)

namespace Impl
variable {I L M : Iface R}

/-- Compile an upper program to the lower layer. Branch conditions read the
abstraction of the concrete state. -/
def compile (A : Impl I L) : Prog I.Op I.St → Prog L.Op L.St
  | .op o => A.code o
  | .skip => .skip
  | .seq p q => .seq (A.compile p) (A.compile q)
  | .ite c p q => .ite (fun t => c (A.abs t)) (A.compile p) (A.compile q)
  | .rep n p => .rep n (A.compile p)

/-- **Exact refinement.** A compiled program does exactly what the upper model
says, at exactly the cost the upper model says, from every concrete state. -/
theorem compile_sim (A : Impl I L) :
    ∀ P, Sim A.abs (exec L.step (A.compile P)) (exec I.step P) := by
  intro P
  induction P with
  | op o => exact A.exact o
  | skip => intro t; exact ⟨rfl, rfl⟩
  | seq p q hp hq =>
    simp only [compile, exec_seq]; exact sim_seq hp hq
  | ite c p q hp hq =>
    intro t
    simp only [compile, exec]
    by_cases hc : c (A.abs t) = true
    · simp only [hc, ite_true]; exact hp t
    · simp only [hc]; exact hq t
  | rep n p hp =>
    simp only [compile, exec_rep]; exact sim_iter hp n

theorem cost_compile (A : Impl I L) (P : Prog I.Op I.St) (t : L.St) :
    cost L (A.compile P) t = cost I P (A.abs t) := (A.compile_sim P t).2

theorem post_compile (A : Impl I L) (P : Prog I.Op I.St) (t : L.St) :
    A.abs (post L (A.compile P) t) = post I P (A.abs t) := (A.compile_sim P t).1

/-- **Layers stack.** Implementing `I` on `L` and `L` on `M` gives an exact
implementation of `I` on `M`. -/
def comp (A : Impl I L) (B : Impl L M) : Impl I M where
  abs t := A.abs (B.abs t)
  code o := B.compile (A.code o)
  exact o := sim_trans (B.compile_sim (A.code o)) (A.exact o)

end Impl
end FormLang
