import FormLang.Stage2.ProofVectorBoot
import FormLang.Stage2.ProofVectorLiveMachine

/-!
# Reached PCs of the static mixed execution

These facts concern the segment selected by the launch. Relating its
instructions to `Live.fetch` still requires justification from current RAM.
-/
namespace FormLang.Stage2.ProofVector.Live
open Simd.VectorMixed (Path ScalarRAM native unpack)

/-- A prefix can end inside an expansion. Even if the next step is blocked,
the boot classification rules out a missing or undecodable instruction. -/
theorem reachable {p isa file d t e i u n} (launch : Boot.Launch p isa file d t)
    (safe : ScalarRAM (unpack 8 isa) 0 d.source)
    (path : Path (native e (Boot.code file (Boot.bytes t))) 0 (d.project t) i u n) :
    ∃ op, Simd.VectorMixed.fetch (Boot.code file (Boot.bytes t)) i = some op := by
  by_cases stop : native e (Boot.code file (Boot.bytes t)) i u = none
  · obtain ⟨op,hit,_⟩ := launch.stopped safe path stop
    exact ⟨op,hit⟩
  cases hit : Simd.VectorMixed.fetch (Boot.code file (Boot.bytes t)) i with
  | some op => exact ⟨op,rfl⟩
  | none => exact False.elim (stop (by rw [native,hit]; rfl))

/-- Two stopped paths from the same start agree on the entire mixed machine,
not just its source observation, and on the exact number of completed steps. -/
theorem stopped_unique {e code pc start i u n j v m}
    (path : Path (native e code) pc start i u n) (stop : native e code i u = none)
    (other : Path (native e code) pc start j v m) (stuck : native e code j v = none) :
    i = j ∧ u = v ∧ n = m := by
  obtain ⟨_,count,tail⟩ := path.factor stop other
  obtain ⟨samePC,sameState,rfl⟩ := tail.stopped stuck
  exact ⟨samePC,sameState,count⟩

end FormLang.Stage2.ProofVector.Live
