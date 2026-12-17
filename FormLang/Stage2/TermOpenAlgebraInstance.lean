import FormLang.Stage2.TermOpenAlgebraOrderedInstance

/-!
# Neutral algebras for arbitrary label types

Forget the order of the finite-observation witness. The neutral and ordered
interfaces therefore use exactly the same carrier, application and heads.
-/
namespace FormLang.Stage2.TermKernel

universe u

namespace TermOpenAlgebra

abbrev R (T : Type u) := TermOpenOrder.D T

export TermOpenOrder (app K S appK appS extensional atom spine_inj)

def algebra (T : Type u) : NeutralAlgebra (R T) T :=
  (TermOpenOrder.algebra T).toNeutralAlgebra

end TermOpenAlgebra

theorem exists_neutralAlgebra (T : Type u) : ∃ R : Type u, Nonempty (NeutralAlgebra R T) :=
  ⟨TermOpenAlgebra.R T, ⟨TermOpenAlgebra.algebra T⟩⟩

end FormLang.Stage2.TermKernel
