import FormLang.Optimal

/-!
# Arbitrary-depth layer stacks

`Tower I M` is a stack of exact, cost-complete implementations from a top
interface `I` down to a machine interface `M`, of any depth. Flattening a tower
gives one exact implementation that is itself cost-complete, so optimal at the
top means optimal on the machine regardless of the number of layers.
-/

namespace FormLang
variable {R : Type}

namespace Impl

/-- The identity layer. -/
def id (I : Iface R) : Impl I I where
  abs s := s
  code o := .op o
  exact _ _ := ⟨rfl, rfl⟩

theorem id_complete (I : Iface R) : (Impl.id I).Complete :=
  ⟨fun s => ⟨s, rfl⟩, fun Q => ⟨Q, fun _ => ⟨rfl, Cost.le_refl _⟩⟩⟩

end Impl

/-- A stack of cost-complete layers from `I` down to `M`. -/
inductive Tower : Iface R → Iface R → Type 1 where
  | base (M : Iface R) : Tower M M
  | cons {I L M : Iface R} (A : Impl I L) (hA : A.Complete) (rest : Tower L M) : Tower I M

namespace Tower
variable {I M : Iface R}

def flatten {I M : Iface R} : Tower I M → Impl I M
  | .base M => Impl.id M
  | .cons A _ rest => A.comp rest.flatten

theorem flatten_complete {I M : Iface R} : (T : Tower I M) → T.flatten.Complete
  | .base M => Impl.id_complete M
  | .cons _ hA rest => Impl.Complete.comp hA rest.flatten_complete

/-- **Optimal at the top ⇒ optimal on the machine**, for stacks of any depth. -/
theorem optimal_on_machine (T : Tower I M) {spec : I.St → I.St → Prop}
    {P : Prog I.Op I.St} (hP : Optimal I spec P) :
    Optimal M (T.flatten.pull spec) (T.flatten.compile P) :=
  Impl.optimal_transfer _ T.flatten_complete hP

/-- Exact cost on the machine equals the top-level model's cost. -/
theorem cost_on_machine (T : Tower I M) (P : Prog I.Op I.St) (t : M.St) :
    cost M (T.flatten.compile P) t = cost I P (T.flatten.abs t) :=
  T.flatten.cost_compile P t

end Tower
end FormLang
