import FormLang.Architecture.ServicePlatformStepMarks

namespace FormLang.Architecture.ServicePlatformReplayMarks
open BootByteWalk Sys.KBootPages ServiceSupervisor ServicePlatformStepMarks

/-- Compute both presence flags before constructing the byte overlay. -/
def compact (ts : List Tenant) (m : Bytes) : Bytes :=
  let hasA := ts.any fun t => root t == root .a
  let hasB := ts.any fun t => root t == root .b
  let first := if hasA then postRam m .a else m
  if hasB then postRam first .b else first

private theorem swapRoots (m : Bytes) :
    postRam (postRam m .b) .a = postRam (postRam m .a) .b := by
  have swap (r : Bytes) (p q : Nat) : access (access r p) q = access (access r q) p := by
    funext j
    by_cases h : p = q
    · rw [h]
    by_cases hp : j = p <;> by_cases hq : j = q <;>
      simp_all [access, mark, Ne.symm h]
  let chain (r : Bytes) (p : Nat) := access (access (access r p) (p+4096)) (p+8192)
  have slide (r : Bytes) (p q : Nat) : access (chain r p) q = chain (access r q) p := by
    unfold chain
    rw [swap _ _ q, swap _ _ q, swap _ _ q]
  let a := root .a * 4096
  let b := root .b * 4096
  change chain (chain m b) a = chain (chain m a) b
  change access (access (access (chain m b) a) (a+4096)) (a+8192) = _
  rw [slide, slide, slide]

theorem exact (ts : List Tenant) (m : Bytes) : compact ts m = marks ts m := by
  have twice (r : Bytes) (t : Tenant) : postRam (postRam r t) t = postRam r t :=
    repeated t r 1
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih =>
    change compact (t :: ts) m = marks ts (postRam m t)
    rw [← ih]
    cases t <;> simp [compact, List.any_cons, root, twice] <;>
      (repeat' split) <;> simp_all only [swapRoots]

end FormLang.Architecture.ServicePlatformReplayMarks
