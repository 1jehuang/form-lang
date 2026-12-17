import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ModuleGuestContract
import FormLang.Stage2.ModuleGuestRuleSearch
import FormLang.Stage2.ModuleGuestRuleTrim

/-! Execution of `statement_space` through the rule tests in slot 16.
The parser's split recovers the exact span still in source memory. Term
records stop at `term`; affine and logic reach `job` before any output
stores. As for `Run`, this is a named guest path, not a machine safety or
resource bound. -/
namespace FormLang.Stage2.ModuleGuest.Rules
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure Scanned (rev : Cells) (k : Nat) (args : Cells) (s t : St) : Prop where
  run : Run B.statement_space s (dest (some (k,args))) t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.p → i ≠ R.ch → i ≠ R.key → i ≠ R.start → i ≠ R.target →
    i ≠ R.split → t.regs i = s.regs i
  goal : At t.mem (t.regs R.target) rev.reverse
  target : s.regs R.p ≤ t.regs R.target
  pos : t.regs R.split = t.regs R.target + rev.length
  hi : t.regs R.split ≤ t.regs R.p
  body : At t.mem (t.regs R.p) args
  stop : t.regs R.p + args.length = t.regs R.stop

theorem scan {body rev suffix args : Cells} {k : Nat} {s : St}
    (found : findRule [] (strip body) = some (rev,suffix)) (hit : marker rev suffix = some (k,args))
    (ok : ∀ c ∈ body, c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (data : At s.mem (s.regs R.p) body) (stop : s.regs R.p + body.length = s.regs R.stop) :
    ∃ t, Scanned rev k args s t := by
  have ne : strip body ≠ [] := by intro eq; rw [eq] at found; contradiction
  obtain ⟨u,sp⟩ := spaces false ne data stop
  let v := setReg u R.target (u.regs R.p)
  have path : Run B.statement_space s B.by v := sp.run.trans (.assign (.label .refl))
  have later : u.regs R.line < u.regs R.p := by
    rw [sp.regs _ (by decide)]; exact Nat.lt_of_lt_of_le line sp.pos
  obtain ⟨t,out⟩ := search (s := v) found (strip_ok ok) later sp.data sp.stop
  rw [hit] at out
  obtain ⟨cut,hi,bodyAt,limit⟩ := out.post
  have target : t.regs R.target = u.regs R.p := out.frame.target
  have eq : strip body = rev.reverse ++ suffix := (findRule_span found).1
  have bytes := sp.data
  have span := sp.stop
  rw [eq] at bytes span
  rw [List.length_append,List.length_reverse] at span
  change t.regs R.split = u.regs R.stop - suffix.length at cut
  refine ⟨t,path.trans out.run,out.frame.mem.trans sp.mem,?_,?_,?_,by omega,hi,bodyAt,limit⟩
  · intro i p c ky b g d
    exact (out.frame.regs i p c ky b d).trans ((ite_eq_right g).trans (sp.regs i p))
  · rw [out.frame.mem,target]; exact (At_append.mp bytes).1
  · rw [target]; exact sp.pos

/-- The goal starts no earlier than the input body. This retains the space
accounted for by the preceding header, even after trimming the goal. -/
theorem classified {s : St} {body : Cells} {r : Rule} (parsed : classify body = some r)
    (ok : ∀ c ∈ body, 1 ≤ c ∧ c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (lo : 8500000 ≤ s.regs R.p) (data : At s.mem (s.regs R.p) body)
    (stop : s.regs R.p + body.length = s.regs R.stop) :
    ∃ t, Classified r s t ∧ s.regs R.p ≤ t.regs R.target := by
  unfold classify at parsed
  obtain ⟨⟨rev,suffix⟩,found,classified⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨k,args⟩,hit,classified⟩ := Option.bind_eq_some_iff.mp classified
  obtain ⟨t,out⟩ := scan found hit (fun c h => (ok c h).2) line data stop
  dsimp only at classified
  split at classified <;> try contradiction
  · cases classified
    exact ⟨t,⟨out.run,out.mem,fun i p c ky _ b g d _ => out.regs i p c ky b g d,
      (fun h => by cases h),fun _ h => by cases h⟩,out.target⟩
  · split at classified <;> try contradiction
    rename_i empty
    have nil := List.isEmpty_iff.mp empty
    subst args
    cases classified
    have limit : t.regs R.p = t.regs R.stop := out.stop
    have path : Run B.affine t B.job (setReg t R.kind 5) :=
      .no (decide_eq_false (not_not_intro limit)) (.assign (.jump .refl))
    exact ⟨_,⟨out.run.trans path,out.mem,
      fun i p c ky kd b g d _ => (ite_eq_right kd).trans (out.regs i p c ky b g d),
      fun _ => rfl,fun _ h => by cases h⟩,out.target⟩
  · obtain ⟨⟨deps,script⟩,used,classified⟩ := Option.bind_eq_some_iff.mp classified
    dsimp only at classified
    split at classified <;> try contradiction
    rename_i ne
    cases classified
    obtain ⟨u,prepared⟩ := prepareLogic (mt List.isEmpty_iff.mpr ne) out.goal
      (Nat.le_trans lo out.target) out.pos out.hi out.body out.stop (uses_iff.mp used)
    have target := prepared.regs R.target (by decide) (by decide) (by decide)
    refine ⟨u,⟨out.run.trans prepared.run,prepared.mem.trans out.mem,
      fun i p c ky kd b g d pr => (prepared.regs i kd pr d).trans (out.regs i p c ky b g d),
      (fun h => by cases h),?_⟩,by rw [target]; exact out.target⟩
    intro proof h
    cases h
    exact ⟨prepared.kind,prepared.slice⟩

/-- Successful source classification justifies all guest tests, including
an empty affine suffix and nonempty logic arguments and goal. -/
theorem api : RuleAPI := by
  constructor
  intro body r s parsed ok line lo data stop
  obtain ⟨t,out,_⟩ := classified parsed ok line lo data stop
  exact ⟨t,out⟩

end FormLang.Stage2.ModuleGuest.Rules
