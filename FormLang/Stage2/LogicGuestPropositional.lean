import FormLang.Stage2.LogicGuestFetch

/-! The six propositional operations. A failed guard leaves the verdict
zero but does not in general suppress the stores in the rest of its block.
These proofs therefore execute the stores even on rejected paths. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost SelfHost.Stage1 AffineGuest LogicCheck
namespace Job
variable {j : Job} {s : MSt} {op h k tag p a b : Nat} {v : Bool}

/-- At each dispatch boundary we have both the register contents and the
read that produced them. Both are proved in `fetch_run`. -/
def Inspected (j : Job) (op h k tag a b : Nat) (s : MSt) : Prop :=
  j.Loaded (j.pass op h) (j.selected op h) tag a b k s ∧ s.regs 12 = op ∧
  triple j.d.frame (j.selected op h) = some (tag,a,b)

/-- Shared last four instructions of `mp` and `at`. -/
theorem append_run (state : j.Active v s) (value : s.regs 18 = b) :
    ∃ t, Exec appendResult s t ∧ j.Out v j.addr j.used (j.appendMem b) t := by
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,_,r10,r11,_⟩ := state
  have := j.bounds
  apply wp_exec
  simp (disch := omega) [appendResult, wp, ready, window, act, execB, addI, stI, small,
    Out, Control, appendMem, *]
  omega

private theorem exact_next : j.next (.exact h) =
    if j.hypPass j.live h && decide (j.hypPtr h = j.g.target) then some (j.used,j.rest)
    else none := by
  unfold next hypPass hypPtr
  rw [step]
  cases j.live <;> cases hyp j.g.ctx h <;> simp

theorem exact_run (state : j.Active (j.hypPass j.live h) s) (ptr : s.regs 14 = j.hypPtr h) :
    ∃ t, Exec doExact s t ∧ j.Result (j.next (.exact h)) t := by
  rw [exact_next]
  suffices ∃ t, Exec doExact s t ∧
      j.Out (j.hypPass j.live h && decide (j.hypPtr h = j.g.target)) (j.addr-2) j.used j.m t by
    obtain ⟨_,e,out⟩ := this
    refine ⟨_,e,out_result out Keeps.refl ?_⟩
    intro ok
    have live := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    exact ⟨by rw [j.here live]; omega, j.pop live⟩
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,_,_,_⟩ := state
  have cmp := compare_zero (j.ptr_bound (j.hyp_valid h)) (j.ptr_bound j.head.1.valid)
  apply wp_exec
  simp [doExact, wp, ready, act, execB, subI, addI, li, nop, Out, Control, *]
  split <;> simp_all

private theorem intro_next (node : triple j.d.frame j.g.target = some (tag,a,b)) :
    j.next .intro = if j.live && decide (tag = 1) then
      some (j.used,⟨b,j.g.ctx ++ [a],j.g.scope⟩ :: j.rest) else none := by
  rw [next,step,node]
  cases j.live <;> simp
  split <;> simp_all

theorem intro_run (state : j.Active (j.live && decide (tag = 1)) s)
    (left : s.regs 17 = a) (right : s.regs 18 = b)
    (node : triple j.d.frame j.g.target = some (tag,a,b)) :
    ∃ t, Exec doIntro s t ∧ j.Result (j.next .intro) t := by
  rw [intro_next node]
  suffices ∃ t, Exec doIntro s t ∧
      j.Out (j.live && decide (tag = 1)) j.addr j.used (j.introMem a b) t by
    obtain ⟨_,e,out⟩ := this
    refine ⟨_,e,out_replace out (j.intro_local a b) ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨ok,eq⟩
    obtain ⟨pa,pb⟩ := j.d.arena.children j.head.1.valid node (.inl eq)
    exact ⟨ok,intro_ram ok pa pb⟩
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,_,r10,r11,_⟩ := state
  have := j.bounds
  apply wp_exec
  simp (disch := omega) [doIntro, wp, ready, window, act, execB, addI, stI, small,
    Out, Control, introMem, appendMem, *]
  omega

private theorem split_next (node : triple j.d.frame j.g.target = some (tag,a,b)) :
    j.next .split = if j.live && decide (tag = 2) then
      some (j.used,{j.g with target := a} :: {j.g with target := b} :: j.rest) else none := by
  rw [next,step,node]
  cases j.live <;> simp
  split <;> simp_all

theorem split_run (state : j.Active (j.live && decide (tag = 2)) s)
    (left : s.regs 17 = a) (right : s.regs 18 = b)
    (node : triple j.d.frame j.g.target = some (tag,a,b)) :
    ∃ t, Exec doSplit s t ∧ j.Result (j.next .split) t := by
  rw [split_next node]
  suffices ∃ t, Exec doSplit s t ∧
      j.Out (j.live && decide (tag = 2)) (j.addr+2) j.used (j.splitMem a b) t by
    obtain ⟨_,e,out⟩ := this
    refine ⟨_,e,out_result out (j.split_local a b) ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨ok,eq⟩
    obtain ⟨pa,pb⟩ := j.d.arena.children j.head.1.valid node (.inr eq)
    exact ⟨by rw [sp_cons, sp_cons, j.here ok],split_ram ok pa pb⟩
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,_,r10,_,r26⟩ := state
  have := j.bounds
  apply wp_exec
  simp (disch := omega) [doSplit, wp, ready, window, act, execB, addI, stI, ldI, small,
    Out, Control, splitMem, *]
  omega

private theorem apply_next (node : triple j.d.frame (j.hypPtr h) = some (tag,a,b)) :
    j.next (.apply h) = if j.hypPass j.live h && decide (tag = 1) && decide (b = j.g.target) then
      some (j.used,{j.g with target := a} :: j.rest) else none := by
  unfold next hypPass
  rw [step]
  unfold hypPtr at node
  cases j.live <;> cases hit : hyp j.g.ctx h <;> simp [hit] at node ⊢
  rw [node]
  split <;> simp_all

theorem apply_run (state : j.Active (j.hypPass j.live h && decide (tag = 1)) s)
    (left : s.regs 17 = a) (right : s.regs 18 = b)
    (node : triple j.d.frame (j.hypPtr h) = some (tag,a,b)) :
    ∃ t, Exec doApply s t ∧ j.Result (j.next (.apply h)) t := by
  rw [apply_next node]
  suffices ∃ t, Exec doApply s t ∧
      j.Out (j.hypPass j.live h && decide (tag = 1) && decide (b = j.g.target)) j.addr
        j.used (upd j.m j.addr a) t by
    obtain ⟨_,e,out⟩ := this
    refine ⟨_,e,out_replace out (j.apply_local a) ?_⟩
    simp only [hypPass,Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨⟨ok,_⟩,eq⟩,_⟩
    have pa := (j.d.arena.children (j.hyp_valid h) node (.inl eq)).1
    exact ⟨ok,apply_ram ok pa⟩
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,_,_,_⟩ := state
  have cap := j.bounds.2.1
  obtain ⟨_,_,_,_,_,_,bound⟩ := read_triple j.d j.ram.input node
  have cmp := compare_zero bound (j.ptr_bound j.head.1.valid)
  apply wp_exec
  simp [doApply, wp, ready, window, act, execB, addI, subI, li, nop, stI, Out, Control, *]
  split <;> simp_all <;> omega

private theorem cases_next (node : triple j.d.frame (j.hypPtr h) = some (tag,a,b)) :
    j.next (.cases h) = if j.hypPass j.live h && decide (tag = 2) then
      some (j.used,{j.g with ctx := j.g.ctx ++ [a,b]} :: j.rest) else none := by
  unfold next hypPass
  rw [step]
  unfold hypPtr at node
  cases j.live <;> cases hit : hyp j.g.ctx h <;> simp [hit] at node ⊢
  rw [node]
  split <;> simp_all

theorem cases_run (state : j.Active (j.hypPass j.live h && decide (tag = 2)) s)
    (left : s.regs 17 = a) (right : s.regs 18 = b)
    (node : triple j.d.frame (j.hypPtr h) = some (tag,a,b)) :
    ∃ t, Exec doCases s t ∧ j.Result (j.next (.cases h)) t := by
  rw [cases_next node]
  suffices ∃ t, Exec doCases s t ∧
      j.Out (j.hypPass j.live h && decide (tag = 2)) j.addr j.used (j.casesMem a b) t by
    obtain ⟨_,e,out⟩ := this
    refine ⟨_,e,out_replace out (j.cases_local a b) ?_⟩
    simp only [hypPass,Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨ok,_⟩,eq⟩
    obtain ⟨pa,pb⟩ := j.d.arena.children (j.hyp_valid h) node (.inr eq)
    exact ⟨ok,cases_ram ok pa pb⟩
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,_,r10,r11,_⟩ := state
  have := j.bounds
  apply wp_exec
  simp (disch := omega) [doCases, wp, ready, window, act, execB, addI, stI, small,
    Out, Control, casesMem, *]
  omega

private theorem mp_tag (state : j.Loaded v p tag a b k s) (bound : tag < 2^64) :
    ∃ t, Exec mpTag s t ∧ j.Active (v && decide (tag = 1)) t ∧
      t.regs 17 = a ∧ t.regs 18 = b ∧ t.regs 23 = k := by
  obtain ⟨⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩,_,r15,r17,r18,r23⟩ := state
  have cmp := compare_zero bound (by decide : 1 < 2^64)
  apply wp_exec
  simp [mpTag, wp, ready, act, execB, subI, addI, li, nop, Active, Out, Control, *]
  split <;> simp_all

private theorem mp_arg (state : j.Active v s) (val : s.regs 16 = j.hypPtr k)
    (left : s.regs 17 = a) (right : s.regs 18 = b) (bound : a < 2^64) :
    ∃ t, Exec mpArg s t ∧ j.Active (v && decide (j.hypPtr k = a)) t ∧ t.regs 18 = b := by
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩ := state
  have cmp := compare_zero (j.ptr_bound (j.hyp_valid k)) bound
  apply wp_exec
  simp [mpArg, wp, ready, act, execB, subI, addI, li, nop, Active, Out, Control, *]
  split <;> simp_all

private theorem mp_next (node : triple j.d.frame (j.hypPtr h) = some (tag,a,b)) :
    j.next (.mp h k) =
      if j.hypPass (j.hypPass j.live h && decide (tag = 1)) k && decide (j.hypPtr k = a) then
        some (j.used,{j.g with ctx := j.g.ctx ++ [b]} :: j.rest) else none := by
  unfold next hypPass hypPtr
  rw [step]
  unfold hypPtr at node
  cases j.live <;> cases hit : hyp j.g.ctx h <;> simp [hit] at node ⊢
  rw [node]
  cases hyp j.g.ctx k <;> split <;> simp_all

theorem mp_run (ins : j.Inspected 5 h k tag a b s) :
    ∃ t, Exec doMp s t ∧ j.Result (j.next (.mp h k)) t := by
  obtain ⟨state,_,node⟩ := ins
  change triple j.d.frame (j.hypPtr h) = some (tag,a,b) at node
  obtain ⟨_,_,_,_,bt,ba,_⟩ := read_triple j.d j.ram.input node
  obtain ⟨_,e1,st1,left,right,arg⟩ := mp_tag state bt
  obtain ⟨_,e2,st2,value,_,l,r,_⟩ := read_hyp (d := 16) st1 arg (.inr ⟨rfl,rfl⟩)
  obtain ⟨_,e3,st3,consequent⟩ := mp_arg st2 value (l.trans left) (r.trans right) ba
  obtain ⟨_,e4,out⟩ := append_run st3 consequent
  rw [mp_next node]
  refine ⟨_,e1.join (e2.join (e3.join e4)),out_replace out (j.append_local b) ?_⟩
  simp only [hypPass, Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨⟨⟨⟨ok,_⟩,eq⟩,_⟩,_⟩
  have pb := (j.d.arena.children (j.hyp_valid h) node (.inl eq)).2
  exact ⟨ok,append_ram ok pb⟩

end Job
end FormLang.Stage2.LogicGuest
