import FormLang.Stage2.ImportsGuestExecution

/-! A malformed list need not be what the guest sees. The zero terminating
an empty sibling stem has the same representation as the end marker. -/
namespace FormLang.Stage2.ImportsGuest
open ProofImports ProofJobs SelfHost SelfHost.Stage1

/-- No disjointness, address limit or fully cleared scratch can distinguish
this longer `At` assertion from a valid frame followed by unrelated words. -/
theorem Input.empty_stem_prefix {s : St} {fs more : List File} {src : Cells}
    (input : Input s (fs ++ ([],src) :: more)) : Input s fs := by
  have eq : ProofImports.frame (fs ++ ([],src) :: more) =
      ProofImports.frame fs ++ (src ++ 0 :: ProofImports.frame more) := by
    simp [ProofImports.frame]
  have data := input.frame
  rw [eq] at data
  exact ⟨input.large,(At_append.mp data).1⟩

/-- `R` containing `F`, followed by an empty sibling stem and body `A`.
The very same concrete RAM meets both `Input` conditions. The named guest
executes to status 0 with bytes `[0,70,0]`, not the specified status 5 for
that *list*. This is outside the admitted host contract. -/
theorem empty_stem_counterexample :
    let good : List File := [([82],[70])]
    let bad : List File := [([82],[70]),([],[65])]
    frame bad = frame good ++ [65,0,0] ∧ run true bad = .error .badSnapshot ∧
    ∃ s t, Input s bad ∧ Input s good ∧ Run B.entry s B.halt t ∧ Result t [] [70] ∧
      ¬ Reply t (run true bad) := by
  intro good bad
  let s : St := ⟨fun _ => 0,fun i => if i = 524284 then 524288 else
    if i = 2700000 then 82 else if i = 2700002 then 70 else if i = 2700005 then 65 else 0⟩
  have input : Input s bad := by
    refine ⟨rfl,?_⟩
    change At s.mem 2700000 [82,0,70,0,0,65,0,0]
    simp only [At_cons,At_nil]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have short := Input.empty_stem_prefix (fs := good) (src := [65]) (more := []) input
  obtain ⟨t,path,out⟩ := resolved (imports := []) (root := [70]) (run_iff.mp rfl) short
  have reject : run true bad = .error .badSnapshot := rfl
  refine ⟨rfl,reject,s,t,input,short,path,out,?_⟩
  rw [reject]
  intro mismatch
  exact absurd (out.status.symm.trans mismatch.status : (0 : Nat) = 5) (by decide)

end FormLang.Stage2.ImportsGuest
