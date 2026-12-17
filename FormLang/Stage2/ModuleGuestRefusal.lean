import FormLang.Stage2.ModuleGuestSpan
import FormLang.Stage2.ModuleGuestLinux

/-! Refusals before splitting the program. A NUL inside either section
would instead delimit it, so non-NUL contents are explicit here. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure Refused (s t : St) : Prop where
  run : Run B.entry s B.halt t
  count : t.mem 524285 = 0
  status : t.mem 524286 = 5
  size : t.mem 524287 = 0
  frame : ∀ i, (i < 524285 ∨ 524287 < i) → (i < 5006 ∨ 5007 < i) → t.mem i = s.mem i

namespace Span
variable {s t : St} {xs imp root : Cells}

private theorem reject_char (room : s.regs R.p < s.mem 5007) (nz : s.mem (s.regs R.p) ≠ 0)
    (bad : allowed (s.mem (s.regs R.p)) ≠ true) :
    Run B.span s B.halt (setReg s R.ch (s.mem (s.regs R.p))) := by
  simp only [allowed,ne_eq,decide_eq_true_eq] at bad
  refine .no (decide_eq_false (Nat.not_le.mpr room)) (.assign (.no (decide_eq_false nz) ?_))
  by_cases hi : s.mem (s.regs R.p) > 127
  · exact .yes (decide_eq_true hi) .refl
  refine .no (decide_eq_false hi) (.no (decide_eq_false (show ¬ s.mem (s.regs R.p) ≥ 32 by omega)) ?_)
  by_cases lo : s.mem (s.regs R.p) < 9
  · exact .yes (decide_eq_true lo) .refl
  exact .no (decide_eq_false lo) (.yes (decide_eq_true (show s.mem (s.regs R.p) > 13 by omega)) .refl)

private theorem reject_scan (data : At s.mem (s.regs R.p) xs) (nz : 0 ∉ xs)
    (bad : ¬(xs.all allowed = true ∧ s.regs R.p + xs.length < s.mem 5007)) :
    ∃ t, Run B.span s B.halt t ∧ t.mem = s.mem := by
  induction xs generalizing s with
  | nil =>
    have full : s.regs R.p ≥ s.mem 5007 := Nat.le_of_not_gt (fun h => bad ⟨rfl,h⟩)
    exact ⟨s,.yes (decide_eq_true full) .refl,rfl⟩
  | cons x xs ih =>
    by_cases full : s.regs R.p ≥ s.mem 5007
    · exact ⟨s,.yes (decide_eq_true full) .refl,rfl⟩
    have room : s.regs R.p < s.mem 5007 := by omega
    obtain ⟨hd,tl⟩ := At_cons.mp data
    by_cases good : allowed x = true
    · let u := setReg (setReg s R.ch (s.mem (s.regs R.p))) R.p (s.regs R.p + 1)
      have step : Run B.span s B.span u := (read_char room (hd.symm ▸ good)).trans
        (.assign (.jump .refl))
      have fail : ¬(xs.all allowed = true ∧ s.regs R.p + 1 + xs.length < s.mem 5007) := by
        rintro ⟨rest,hi⟩
        exact bad ⟨Bool.and_eq_true_iff.mpr ⟨good,rest⟩,by rw [List.length_cons]; omega⟩
      obtain ⟨t,run,same⟩ := ih (s := u) tl (fun h => nz (.tail x h)) fail
      exact ⟨t,step.trans run,same⟩
    · have nonzero : s.mem (s.regs R.p) ≠ 0 := fun h => nz (List.mem_cons.mpr (.inl (h.symm.trans hd)))
      exact ⟨_,reject_char room nonzero (by rwa [hd]),rfl⟩

private theorem refused (path : Run B.entry s B.halt t) (same : t.mem = (initial s).mem) :
    Refused s t :=
  ⟨path,congrFun same _,congrFun same _,congrFun same _,
   fun a h k => (congrFun same _).trans (frame _ a h k)⟩

/-- Every invalid alphabet or span check takes the real error-5 path,
including both the aggregate limit and the individual root limit. -/
theorem reject (input : Input imp root s) (i0 : 0 ∉ imp) (r0 : 0 ∉ root)
    (bad : spanOK true imp root ≠ true) : ∃ t, Refused s t := by
  obtain ⟨i,rest⟩ := At_append.mp input.data
  obtain ⟨zero,data⟩ := At_cons.mp rest
  by_cases ok : imp.all allowed = true ∧ imp.length < 786434
  · have text : At s.mem 8500000 (imp ++ [0]) :=
      At_append.mpr ⟨i,At_cons.mpr ⟨zero,At_nil _ _⟩⟩
    obtain ⟨t,path,mem,p,_⟩ := first input.large text ok.1 ok.2
    by_cases valid : root.all allowed = true ∧ imp.length + root.length ≤ 786432
    · obtain ⟨u,run,same,q,r⟩ := both input ok.1 valid.1 valid.2
      have over : u.regs R.p > u.regs R.root + 131072 := by
        rw [q,r]
        simp only [spanOK,ne_eq,budget,ite_true,Bool.and_eq_true,decide_eq_true_eq,
          ok.1,valid.1,valid.2,true_and,and_true] at bad
        omega
      exact ⟨u,refused (run.trans (.yes (decide_eq_true over) .refl)) same⟩
    · have raw : At t.mem (t.regs R.p) root := by
        rw [p,mem]; exact keep (At_append.mp data).1 (by unfold rootBase; omega)
      have fail : ¬(root.all allowed = true ∧ t.regs R.p + root.length < t.mem 5007) := by
        rw [mem,p]
        change ¬(root.all allowed = true ∧ 8500000 + imp.length + 1 + root.length < 9286434)
        exact fun h => valid ⟨h.1,by omega⟩
      obtain ⟨u,run,same⟩ := reject_scan raw r0 fail
      exact ⟨u,refused (path.trans run) (same.trans mem)⟩
  · have fail : ¬(imp.all allowed = true ∧ 8500000 + imp.length < 9286434) :=
      fun h => ok ⟨h.1,by omega⟩
    obtain ⟨u,run,same⟩ := reject_scan (s := initial s) (keep (a := 8500000) i (by decide)) i0 fail
    exact ⟨u,refused ((entry input.large).trans run) same⟩

open LinuxExec (Entry view)

theorem verified_reject {bs : Artifact.Bytes} {w x} (ok : LinuxSeed.verify bs = true)
    (entry : Entry w x) (safe : Safe w x) (input : Input imp root (named w x))
    (i0 : 0 ∉ imp) (r0 : 0 ∉ root) (bad : spanOK true imp root ≠ true) :
    ∃ y t, Invocation bs w x y t ∧ Refused (named w x) t ∧ (view w y).mem 524285 = 0 ∧
      (view w y).mem 524286 = 5 ∧ (view w y).mem 524287 = 0 := by
  obtain ⟨t,done⟩ := reject input i0 r0 bad
  obtain ⟨y,call⟩ := verified_run ok entry safe done.run
  exact ⟨y,t,call,done,(call.ram _ (by decide)).trans done.count,
    (call.ram _ (by decide)).trans done.status,(call.ram _ (by decide)).trans done.size⟩

end Span
end FormLang.Stage2.ModuleGuest
