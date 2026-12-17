import FormLang.Stage2.ModuleGuestDecideRuleSearch
import FormLang.Stage2.ModuleGuestRawLogic
import FormLang.Stage2.ModuleGuestRule

/-! At a recognized tag a term always classifies, an affine rule must end
immediately, and logic checks for both arguments and a goal. The guest does
not inspect the `use` syntax until after the job header, so preserve that
raw slice rather than claiming the rule scanner rejected it. -/
namespace FormLang.Stage2.ModuleGuest.Rules
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t : St} {body rev suffix args : Cells} {k : Nat}

private theorem rejectedTag (bad : classify body = none)
    (found : findRule [] (strip body) = some (rev,suffix))
    (hit : marker rev suffix = some (k,args)) :
    (k = 5 ∧ args ≠ []) ∨
    (k = 4 ∧ ((strip rev).reverse = [] ∨ readUses (args.splitOn 59) = none)) := by
  have kinds : k = 3 ∨ k = 5 ∨ k = 4 := by
    unfold marker at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    unfold tag at hit
    dsimp only at hit
    split at hit
    · cases hit; exact .inl rfl
    split at hit
    · cases hit; exact .inr (.inl rfl)
    split at hit <;> try contradiction
    cases hit; exact .inr (.inr rfl)
  rcases kinds with rfl | rfl | rfl
  · simp [classify,found,hit] at bad
  · exact .inl ⟨rfl,by simpa [classify,found,hit] using bad⟩
  · refine .inr ⟨rfl,?_⟩
    cases used : readUses (args.splitOn 59) with
    | none => exact .inr rfl
    | some parsed =>
      obtain ⟨deps,script⟩ := parsed
      exact .inl (by simpa [classify,found,hit,used] using bad)

private theorem affineFailure (out : Scanned rev 5 args s t) (extra : args ≠ []) :
    Blocked B.statement_space s := by
  have len := List.length_pos_iff.mpr extra
  have stop := out.stop
  have different : t.regs R.p ≠ t.regs R.stop := by omega
  have path : Run B.affine t B.invalid t := .yes (decide_eq_true different) .refl
  exact Blocked.invalid.same (out.run.trans path) out.mem

private theorem logicFailure (out : Scanned rev 4 args s t) (lo : 8500000 ≤ s.regs R.p)
    (bad : (strip rev).reverse = [] ∨ readUses (args.splitOn 59) = none) :
    Blocked B.statement_space s ∨ ∃ v, MalformedLogic s v ∧ s.regs R.p ≤ v.regs R.target := by
  by_cases empty : args = []
  · subst args
    have done : t.regs R.p ≥ t.regs R.stop := Nat.le_of_eq out.stop.symm
    have path : Run B.logic t B.invalid t := .yes (decide_eq_true done) .refl
    exact .inl (Blocked.invalid.same (out.run.trans path) out.mem)
  have len := List.length_pos_iff.mpr empty
  have stop := out.stop
  have live : ¬ t.regs R.p ≥ t.regs R.stop := by omega
  let u := setReg (setReg t R.kind 4) R.proof (t.regs R.p)
  have enter : Run B.logic t B.trim u :=
    .no (decide_eq_false live) (.assign (.assign (.label .refl)))
  obtain ⟨v,goal⟩ := trim (s := u) out.goal out.pos
  have path := (out.run.trans enter).trans goal.run
  have mem : v.mem = s.mem := goal.mem.trans out.mem
  by_cases nil : (strip rev).reverse = []
  · rw [ite_eq_left nil] at path
    exact .inl (Blocked.invalid.same path mem)
  rw [ite_eq_right nil] at path
  have proof : v.regs R.proof = t.regs R.p := goal.regs _ (by decide)
  have limit : v.regs R.stop = t.regs R.stop := goal.regs _ (by decide)
  have target : v.regs R.target = t.regs R.target := goal.regs _ (by decide)
  have lower : s.regs R.p ≤ v.regs R.target := by rw [target]; exact out.target
  refine .inr ⟨v,⟨path,mem,?_,goal.regs _ (by decide),?_⟩,lower⟩
  · intro i p c ky kd b g d pr
    rw [goal.regs i d]
    simp only [u,setReg,ite_eq_right kd,ite_eq_right pr]
    exact out.regs i p c ky b g d
  · exact ⟨(strip rev).reverse,args,⟨goal.goalAt,nil,Nat.le_trans lo lower,goal.pos,
      by rw [proof]; exact Nat.le_trans goal.hi out.hi,
      by rw [goal.mem,proof]; exact out.body,by rwa [proof,limit]⟩,bad.resolve_left nil⟩

/-- With `Pending` status cells, a failed source classification either
halts the named guest with an error or reaches `job` with an unparseable
logic slice. The goal and arguments then start no earlier than the body. -/
theorem blockedFrom {s : St} {body : Cells} (bad : classify body = none)
    (ok : ∀ c ∈ body, 1 ≤ c ∧ c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (lo : 8500000 ≤ s.regs R.p) (data : At s.mem (s.regs R.p) body)
    (stop : s.regs R.p + body.length = s.regs R.stop) :
    Blocked B.statement_space s ∨ ∃ t, MalformedLogic s t ∧ s.regs R.p ≤ t.regs R.target := by
  have small : ∀ c ∈ body, c ≤ 127 := fun c h => (ok c h).2
  cases found : findRule [] (strip body) with
  | none => exact .inl (exhausted found small line data stop)
  | some pair =>
    obtain ⟨rev,suffix⟩ := pair
    obtain ⟨⟨k,args⟩,hit⟩ := Option.isSome_iff_exists.mp (findRule_span found).2
    obtain ⟨t,out⟩ := scan found hit small line data stop
    rcases rejectedTag bad found hit with ⟨rfl,extra⟩ | ⟨rfl,invalid⟩
    · exact .inl (affineFailure out extra)
    · exact logicFailure out lo invalid

end FormLang.Stage2.ModuleGuest.Rules
