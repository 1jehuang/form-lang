import FormLang.Stage2.LogicGuestUniversal

/-! All dispatch and stop conditions are computed by the actual machine
instructions. The step theorem starts at the raw cursor with *no* register
set up for a particular tactic. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost.Stage1 AffineGuest LogicCheck
namespace Job
variable {j : Job} {s : MSt} {op h k tag a b : Nat} {tac : Tactic}

private theorem threshold (ins : j.Inspected op h k tag a b s) {n} (fits : n < 2^64) :
    ∃ t, Exec (li 24 n ⨾ subI 24 12 24) s t ∧ j.Inspected op h k tag a b t ∧ t.regs 24 = op-n := by
  obtain ⟨⟨⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩,r14,r15,r17,r18,r23⟩,
    r12,node⟩ := ins
  apply wp_exec
  simp [wp, ready, act, execB, li, subI, Inspected, Loaded, Active, Out, Control, *]

private theorem exact_test (ins : j.Inspected op h k tag a b s) (bound : op ≤ 4) :
    ∃ t, Exec (subI 19 12 2 ⨾ subI 20 2 12 ⨾ addI 19 19 20) s t ∧
      j.Inspected op h k tag a b t ∧ (t.regs 19 = 0 ↔ op = 2) := by
  obtain ⟨⟨⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩,r14,r15,r17,r18,r23⟩,
    r12,node⟩ := ins
  have cmp := compare_zero (show op < 2^64 by omega) (by decide : 2 < 2^64)
  apply wp_exec
  simp [wp, ready, act, execB, addI, subI, Inspected, Loaded, Active, Out, Control, *]

private def norm (op : Nat) := if op-2 = 0 then op else op-2-1

private theorem normalize (ins : j.Inspected op h k tag a b s) :
    ∃ t, Exec (subI 19 12 2 ⨾ .ifz 19 nop (subI 12 19 1)) s t ∧
      j.Loaded (j.pass op h) (j.selected op h) tag a b k t ∧
        t.regs 12 = norm op ∧ t.regs 19 = op-2 := by
  obtain ⟨⟨⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩,r14,r15,r17,r18,r23⟩,
    r12,_⟩ := ins
  apply wp_exec
  simp [wp, ready, act, execB, subI, nop, Loaded, Active, Out, Control, norm, *]
  split <;> simp_all

private theorem tag_run (ins : j.Inspected op h k tag a b s) (bound : op ≤ 4) :
    ∃ t, Exec tagTest s t ∧ j.Active (j.pass op h && decide (tag = norm op + 1)) t ∧
      t.regs 17 = a ∧ t.regs 18 = b ∧ t.regs 12 = norm op ∧ t.regs 19 = op-2 := by
  obtain ⟨_,_,_,_,tagBound,_,_⟩ := read_triple j.d j.ram.input ins.2.2
  obtain ⟨x,first,state,r12,r19⟩ := normalize ins
  suffices ∃ t, Exec (addI 20 12 1 ⨾ subI 21 15 20 ⨾ subI 22 20 15 ⨾ addI 21 21 22 ⨾
      .ifz 21 nop (li 3 0)) x t ∧ j.Active (j.pass op h && decide (tag = norm op + 1)) t ∧
      t.regs 17 = a ∧ t.regs 18 = b ∧ t.regs 12 = norm op ∧ t.regs 19 = op-2 by
    obtain ⟨_,second,post⟩ := this
    exact ⟨_,first.join second,post⟩
  obtain ⟨⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩,_,r15,r17,r18,_⟩ := state
  have fits : norm op + 1 < 2^64 := by unfold norm; split <;> omega
  have sum := small fits
  have cmp := compare_zero tagBound fits
  apply wp_exec
  simp [wp, ready, act, execB, li, nop, subI, addI, Active, Out, Control, *]
  split <;> simp_all

private theorem connective_run (ins : j.Inspected op h k tag a b s)
    (code : decode (op,h,k) = some tac) (bound : op ≤ 4) (ne : op ≠ 2) :
    ∃ t, Exec connective s t ∧ j.Result (j.next tac) t := by
  obtain ⟨_,test,state,left,right,kind,src⟩ := tag_run ins bound
  have node := ins.2.2
  have which : op = 0 ∨ op = 1 ∨ op = 3 ∨ op = 4 := by omega
  rcases which with rfl | rfl | rfl | rfl <;> cases code
  · obtain ⟨_,e,res⟩ := intro_run state left right node
    exact ⟨_,test.join (.seq (.zero kind (.zero src e)) (exec_nop _)),res⟩
  · obtain ⟨_,e,res⟩ := split_run state left right node
    exact ⟨_,test.join (.seq (.nonzero (by rw [kind]; decide) (.zero src e)) (exec_nop _)),res⟩
  · obtain ⟨_,e,res⟩ := apply_run (h := h) state left right node
    exact ⟨_,test.join (.seq (.zero kind (.nonzero (by rw [src]; decide) e)) (exec_nop _)),res⟩
  · obtain ⟨_,e,res⟩ := cases_run (h := h) state left right node
    exact ⟨_,test.join (.seq (.nonzero (by rw [kind]; decide) (.nonzero (by rw [src]; decide) e))
      (exec_nop _)),res⟩

private theorem normal_run (ins : j.Inspected op h k tag a b s)
    (code : decode (op,h,k) = some tac) (bound : op ≤ 4) :
    ∃ t, Exec normal s t ∧ j.Result (j.next tac) t := by
  obtain ⟨_,test,state,eq⟩ := exact_test ins bound
  by_cases matchOp : op = 2
  · subst op
    cases code
    obtain ⟨_,e,res⟩ := exact_run (h := h) state.1.1 state.1.2.1
    exact ⟨_,test.join (.zero (eq.mpr rfl) e),res⟩
  · obtain ⟨_,e,res⟩ := connective_run state code bound matchOp
    exact ⟨_,test.join (.nonzero (mt eq.mp matchOp) e),res⟩

private theorem propositional_run (ins : j.Inspected op h k tag a b s)
    (code : decode (op,h,k) = some tac) (bound : op ≤ 5) :
    ∃ t, Exec propositional s t ∧ j.Result (j.next tac) t := by
  obtain ⟨_,test,state,flag⟩ := threshold ins (by decide : 4 < 2^64)
  by_cases low : op ≤ 4
  · obtain ⟨_,e,res⟩ := normal_run state code low
    exact ⟨_,test.join (.zero (by omega) e),res⟩
  · have high : op = 5 := by omega
    subst op
    cases code
    obtain ⟨_,e,res⟩ := mp_run state
    exact ⟨_,test.join (.nonzero (by omega) e),res⟩

private theorem decoded_bound (code : decode (op,h,k) = some tac) : op ≤ 7 := by
  by_cases bound : op ≤ 7
  · exact bound
  · rw [show op = (op-8)+8 by omega] at code
    contradiction

private theorem dispatch_run (ins : j.Inspected op h k tag a b s)
    (code : decode (op,h,k) = some tac) :
    ∃ t, Exec dispatch s t ∧ j.Result (j.next tac) t := by
  obtain ⟨_,test,state,flag⟩ := threshold ins (by decide : 5 < 2^64)
  by_cases low : op ≤ 5
  · obtain ⟨_,e,res⟩ := propositional_run state code low
    exact ⟨_,test.join (.zero (by omega) e),res⟩
  · have bound := decoded_bound code
    have which : op = 6 ∨ op = 7 := by omega
    have decoded : tac = if op = 6 then .generalize k else .atIndex h k := by
      rcases which with rfl | rfl <;> cases code <;> rfl
    obtain ⟨_,e,res⟩ := universal_run state which flag
    rw [decoded]
    exact ⟨_,test.join (.nonzero (by omega) e),res⟩

private theorem stop_run {r} (done : j.Result r s) :
    ∃ t, Exec stopOnError s t ∧ j.Result r t ∧ (r = none → t.regs 5 = 0) := by
  cases r with
  | none =>
    obtain ⟨bad,input⟩ := done
    apply wp_exec
    simp [stopOnError, wp, ready, act, execB, li, Result, bad, input]
  | some pair =>
    obtain ⟨u,gs⟩ := pair
    have ok : s.regs 3 = 1 := done.1.2.2.1
    exact ⟨_, .nonzero (by omega) (exec_nop _), done, by simp⟩

/-- One complete iteration, including rejected operations, arbitrary
ignored argument words and the sentinel path for an exhausted stack. -/
theorem body_run (start : j.Entry s) (decoded : (triple j.d.frame j.pc).bind decode = some tac) :
    ∃ t, Exec body s t ∧ j.Result (j.next tac) t ∧ (j.next tac = none → t.regs 5 = 0) := by
  obtain ⟨⟨op,h,k⟩,tr,code⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_,tag,a,b,read,state,cmd,node⟩ := fetch_run start tr
  obtain ⟨_,execute,res⟩ := dispatch_run (j := j) (h := h) ⟨state,cmd,node⟩ code
  obtain ⟨_,stop,done⟩ := stop_run res
  exact ⟨_,read.join (execute.join stop),done⟩

end Job
end FormLang.Stage2.LogicGuest
