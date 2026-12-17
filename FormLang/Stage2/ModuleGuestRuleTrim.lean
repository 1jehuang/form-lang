import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ModuleGuestContract

/-! In the source classifier the goal is accumulated in reverse. Each
successful subtraction in `trim` removes exactly one leading space of that
reversed list. The argument slice starts immediately after `logic`, before
any separation of `use` commands from the proof script. -/
namespace FormLang.Stage2.ModuleGuest.Rules
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s : St} {rev args script : Cells} {deps : List Cells}

structure Trimmed (goal : Cells) (s t : St) : Prop where
  run : Run B.trim s (if goal = [] then B.invalid else B.job) t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.split → t.regs i = s.regs i
  goalAt : At t.mem (t.regs R.target) goal
  pos : t.regs R.split = t.regs R.target + goal.length
  hi : t.regs R.split ≤ s.regs R.split

/-- Trimming does not inspect the arguments. If every goal byte was a
space, the split reaches the target and the guest takes its invalid guard. -/
theorem trim (data : At s.mem (s.regs R.target) rev.reverse)
    (pos : s.regs R.split = s.regs R.target + rev.length) :
    ∃ t, Trimmed (strip rev).reverse s t := by
  induction rev generalizing s with
  | nil =>
    have done : s.regs R.split ≤ s.regs R.target := Nat.le_of_eq pos
    exact ⟨s,.yes (decide_eq_true done) .refl,rfl,fun _ _ => rfl,data,pos,Nat.le_refl _⟩
  | cons c rev ih =>
    rw [List.length_cons] at pos
    have live : ¬ s.regs R.split ≤ s.regs R.target := by omega
    have offset : s.regs R.split - 1 = s.regs R.target + rev.length := by omega
    rw [List.reverse_cons] at data
    obtain ⟨rest,last⟩ := At_append.mp data
    rw [List.length_reverse,←offset] at last
    have byte := (At_cons.mp last).1
    by_cases small : c ≤ 32
    · have eq : strip (c :: rev) = strip rev := by simp [strip,space,small]
      rw [eq]
      let u := setReg s R.split (s.regs R.split - 1)
      have step : Run B.trim s B.trim u := .no (decide_eq_false live)
        (.no (decide_eq_false (show ¬ s.mem (s.regs R.split - 1) > 32 by omega))
          (.assign (.jump .refl)))
      obtain ⟨t,out⟩ := ih (s := u) rest offset
      exact ⟨t,step.trans out.run,out.mem,fun i h => (out.regs i h).trans (ite_eq_right h),
        out.goalAt,out.pos,Nat.le_trans out.hi (Nat.sub_le _ _)⟩
    · have eq : strip (c :: rev) = c :: rev := by simp [strip,space,small]
      rw [eq]
      refine ⟨s,?_,rfl,fun _ _ => rfl,
        by rwa [List.reverse_cons],by rwa [List.length_reverse,List.length_cons],Nat.le_refl _⟩
      rw [ite_eq_right (show (c :: rev).reverse ≠ [] by simp)]
      exact .no (decide_eq_false live) (.yes (decide_eq_true
        (show s.mem (s.regs R.split - 1) > 32 by omega)) .refl)

structure Prepared (p : Logic) (s t : St) : Prop where
  run : Run B.logic s B.job t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.kind → i ≠ R.proof → i ≠ R.split → t.regs i = s.regs i
  kind : t.regs R.kind = 4
  slice : LogicSlice p t

theorem prepareLogic (ne : (strip rev).reverse ≠ []) (data : At s.mem (s.regs R.target) rev.reverse)
    (lo : 8500000 ≤ s.regs R.target) (pos : s.regs R.split = s.regs R.target + rev.length)
    (hi : s.regs R.split ≤ s.regs R.p) (body : At s.mem (s.regs R.p) args)
    (stop : s.regs R.p + args.length = s.regs R.stop) (parsed : Uses (args.splitOn 59) deps script) :
    ∃ t, Prepared ⟨(strip rev).reverse,deps,script⟩ s t := by
  have nonempty : args ≠ [] := by
    intro h
    subst args
    have := uses_iff.mpr parsed
    contradiction
  have len := List.length_pos_iff.mpr nonempty
  have live : ¬ s.regs R.p ≥ s.regs R.stop := by omega
  let u := setReg (setReg s R.kind 4) R.proof (s.regs R.p)
  have path : Run B.logic s B.trim u :=
    .no (decide_eq_false live) (.assign (.assign (.label .refl)))
  obtain ⟨t,out⟩ := trim (s := u) data pos
  have run := out.run
  rw [ite_eq_right ne] at run
  have proof : t.regs R.proof = s.regs R.p := out.regs _ (by decide)
  have limit : t.regs R.stop = s.regs R.stop := out.regs _ (by decide)
  have target : t.regs R.target = s.regs R.target := out.regs _ (by decide)
  refine ⟨t,path.trans run,out.mem,?_,out.regs _ (by decide),out.goalAt,ne,
    by rwa [target],out.pos,by rw [proof]; exact Nat.le_trans out.hi hi,
    args,by rw [out.mem,proof]; exact body,by rwa [proof,limit],parsed⟩
  intro i k p d
  rw [out.regs i d]
  simp only [u,setReg,ite_eq_right k,ite_eq_right p]

end FormLang.Stage2.ModuleGuest.Rules
