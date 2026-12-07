import FormLang.Experiments.SimdPairSum

/-! An unknown timing law is a parameter, not a default unit cost. Keep the
architectural objective distinct from any proposed execution-time objective. -/
namespace FormLang.Experiments.DocumentedOnly
open FormLang.SimdPairSum

/-- A claim must hold in every nonempty family member allowed by the contract. -/
structure Contract (World : Type) where
  allows : World → Prop
  consistent : ∃ w, allows w

def Guaranteed {W : Type} (c : Contract W) (claim : W → Prop) : Prop :=
  ∀ w, c.allows w → claim w

theorem refine {W : Type} {a b : Contract W} {claim : W → Prop}
    (narrows : ∀ w, b.allows w → a.allows w) (h : Guaranteed a claim) :
    Guaranteed b claim := fun w hw => h w (narrows w hw)

/-- A deliberately unspecified runtime price for each routine; not a CPU model. -/
abbrev Timing := Kernel → Nat

def unspecified : Contract Timing := ⟨fun _ => True, ⟨fun _ => 1, trivial⟩⟩

theorem pair_load_minimum (xs : List UInt64) (other : List Load)
    (covers : xs.length ≤ words other) : Guaranteed unspecified
      (fun _ => (simd 0 0 xs).loads.length ≤ other.length) := by
  intro _ _
  rw [(simd_exact xs 0 0).2.2]
  exact pack_lower other xs.length covers

/-- No timing ordering (not even weak dominance) follows from silence on timing. -/
theorem no_time_ranking :
    ¬ Guaranteed unspecified (fun t => t .pairSum ≤ t .scalarSum) ∧
    ¬ Guaranteed unspecified (fun t => t .scalarSum ≤ t .pairSum) := by
  constructor
  · intro h
    exact (by decide : ¬ 2 ≤ 1) (h (fun | .pairSum => 2 | .scalarSum => 1) trivial)
  · intro h
    exact (by decide : ¬ 2 ≤ 1) (h (fun | .pairSum => 1 | .scalarSum => 2) trivial)

end FormLang.Experiments.DocumentedOnly
