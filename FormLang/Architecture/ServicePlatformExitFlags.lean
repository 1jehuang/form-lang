import FormLang.Architecture.ServicePlatformExitRun

namespace FormLang.Architecture.ServicePlatformExitFlags
open Backend.X64 Backend.X64ShippedAccept
open ServicePlatformExitRun (flags)
open ServicePlatformShimReturn (publish)

-- The only entry to the result moves and pops is the taken loop-exit
-- branch. No other edge may bypass the TEST immediately before it.
private def interior (pc : Int) : Bool := pc != 13 && pc < 75

private def check (pc : Int) (i : XInstr) : Bool :=
  if pc = 12 then i == .test 2
  else if pc = 13 then i == .jz 62
  else if 75 ≤ pc then match i with
    | .movR .. | .pop .. | .ret => true
    | _ => false
  else match i with
    | .jz o => interior (pc+o) && interior (pc+1)
    | .jmp o => interior (pc+o)
    | _ => interior (pc+1)

private theorem checked : ∀ k : Fin 84,
    (fetchX Invoke.program k.val).all (check k.val) = true := by decide +kernel

private theorem edge {pc i} (f : fetchX Invoke.program pc = some i) : check pc i = true := by
  have pos : 0 ≤ pc := by by_cases h : 0 ≤ pc; exact h; simp [fetchX,h] at f
  have bound : pc.toNat < Invoke.program.length := by
    rw [fetchX, ite_eq_left pos] at f
    exact (List.getElem?_eq_some_iff.mp f).choose
  rw [show Invoke.program.length = 84 by rfl] at bound
  have h := checked ⟨pc.toNat,bound⟩
  simp only [Int.toNat_of_nonneg pos, f, Option.all] at h
  exact h

private def Inv (pc : Int) (x : XSt) : Prop :=
  (pc = 13 → x.cf = false) ∧ (75 ≤ pc → x.cf = false ∧ x.zf = true)

private theorem step {pc j i x} (f : fetchX Invoke.program pc = some i)
    (n : next i pc x = some j) (h : Inv pc x) : Inv j (exec1 i x) := by
  have a := edge f
  unfold check at a
  split at a
  · rename_i eq
    simp only [beq_iff_eq] at a
    subst i pc
    simp [next] at n
    subst j
    exact ⟨fun _ => rfl, by omega⟩
  split at a
  · rename_i eq
    simp only [beq_iff_eq] at a
    subst i pc
    cases z : x.zf <;> simp [next,z] at n <;> subst j
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, fun _ => ⟨h.1 rfl,z⟩⟩
  split at a
  · rename_i ge
    cases i <;> simp only [next, reduceCtorEq, Option.some.injEq, Bool.false_eq_true] at a n
    all_goals exact ⟨by omega, fun _ => h.2 ge⟩
  · have inside : interior j = true := by
      cases i <;> simp only [next, reduceCtorEq, Option.some.injEq, Bool.and_eq_true] at a n
      all_goals subst j
      all_goals first | exact a | split <;> first | exact a.1 | exact a.2
    simp [interior] at inside
    exact ⟨by omega, by omega⟩

private theorem path {pc x j y n} (r : XSteps Invoke.program pc x j y n)
    (h : Inv pc x) : Inv j y := by
  induction r with
  | refl => exact h
  | step f n _ ih => exact ih (step f n h)

theorem fixed_at {x y : XSt} {n}
    (run : XSteps Invoke.program 0 x Guest.Low.Wrapper.exitPC y n)
    (df : x.df = false) : flags (publish y) = 0x242 := by
  obtain ⟨cf,zf⟩ := (path run ⟨by omega, by omega⟩).2 (by decide +kernel)
  change 0x202 + y.cf.toNat + 64*y.zf.toNat + 1024*y.df.toNat = _
  rw [cf,zf,run.df,df]
  rfl

theorem fixed {ram x scratch gf retire B lsr o e w q d v out z y m}
    {p : ServiceRun.Pair staged B lsr}
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m) : flags (publish y) = 0x242 :=
  fixed_at r.trace.outcome.run.path c.entry.df

theorem agree {ram x scratch gf retire B lsr o e w q d v out z y m o1 e1 w1 q1 d1 v1 out1 z1 y1 m1}
    {p : ServiceRun.Pair staged B lsr}
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (b : ServicePlatformShim.Called ram x scratch gf retire p o1 e1 w1 q1 d1 v1 out1 z1)
    (s : ServicePlatformInvoke.Pending p x v1 z1 y1 m1) :
    flags (publish y) = flags (publish y1) :=
  (fixed c r).trans (fixed b s).symm

#print axioms fixed_at
#print axioms fixed
#print axioms agree
end FormLang.Architecture.ServicePlatformExitFlags
