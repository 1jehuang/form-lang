import FormLang.Stage2.LogicGuestPropositional

/-! The inner Sys loop visits the *active* parent chain, not the numeric
interval of all previously allocated indices. Siblings can consume global
indices without making them available in this branch. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost.Stage1 AffineGuest LogicCheck
namespace Job
variable {j : Job} {s : MSt} {q i x parent : Nat}

private theorem walk_step (state : j.Active true s) (value : s.regs 18 = q)
    (cursor : s.regs 19 = x) (unset : s.regs 22 = 0) (index : s.regs 23 = i)
    (bound : i < 2^64) (le : x ≤ j.used) (link : j.m (80000+x) = parent) :
    ∃ t, Exec walk s t ∧ j.Active true t ∧ t.regs 18 = q ∧
      t.regs 19 = (if i = x then 0 else parent) ∧ t.regs 22 = (decide (i = x)).toNat ∧
      t.regs 23 = i := by
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩ := state
  have limit := j.bounds.2.2.2
  have cmp := compare_zero bound (show x < 2^64 by omega)
  have addr : plus 80000 x = 80000+x := small (by omega)
  have fits : 80000+x < window := by unfold window; omega
  apply wp_exec
  simp [walk, wp, ready, act, execB, subI, addI, li, ldI, Active, Out, Control, *]
  split <;> simp_all

private theorem walk_run {scope : List Nat} (chain : Chain j.m j.used scope)
    (state : j.Active true s) (value : s.regs 18 = q)
    (cursor : s.regs 19 = leader scope) (unset : s.regs 22 = 0) (index : s.regs 23 = i)
    (bound : i < 2^64) :
    ∃ t, Exec (.whilenz 19 walk) s t ∧ j.Active true t ∧ t.regs 18 = q ∧
      t.regs 22 = (decide (i ∈ scope)).toNat := by
  induction scope generalizing s with
  | nil => exact ⟨s, .stop cursor, state, value, by simp [unset]⟩
  | cons x xs ih =>
    obtain ⟨pos,le,link,rest⟩ := chain
    change s.regs 19 = x at cursor
    have go : s.regs 19 ≠ 0 := by omega
    obtain ⟨t,e,next,q',ptr,flag,i'⟩ := walk_step state value cursor unset index bound le link
    by_cases eq : i = x
    · rw [ite_eq_left eq] at ptr
      exact ⟨_, .more go e (.stop ptr), next, q', by simp [flag,eq]⟩
    · rw [ite_eq_right eq] at ptr
      obtain ⟨_,loop,done,out,found⟩ := ih rest next q' ptr (by simp [flag,eq]) i'
      exact ⟨_, .more go e loop, done, out, by simpa [eq] using found⟩

private theorem start_walk (state : j.Active true s) (value : s.regs 18 = q)
    (cursor : s.regs 19 = leader j.g.scope) (index : s.regs 23 = i) :
    ∃ t, Exec (li 22 0) s t ∧ j.Active true t ∧ t.regs 18 = q ∧
      t.regs 19 = leader j.g.scope ∧ t.regs 22 = 0 ∧ t.regs 23 = i := by
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩ := state
  apply wp_exec
  simp [wp, ready, act, execB, li, Active, Out, Control, *]

private theorem end_walk (state : j.Active true s) (value : s.regs 18 = q)
    (found : s.regs 22 = (decide (i ∈ j.g.scope)).toNat) :
    ∃ t, Exec (.ifz 22 (li 3 0) nop) s t ∧ j.Active (decide (i ∈ j.g.scope)) t ∧ t.regs 18 = q := by
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩ := state
  apply wp_exec
  by_cases hit : i ∈ j.g.scope <;>
    simp [wp, ready, act, execB, li, nop, Active, Out, Control, *]

theorem at_run (live : j.live = true) (state : j.Active true s) (value : s.regs 18 = q)
    (cursor : s.regs 19 = leader j.g.scope) (index : s.regs 23 = i)
    (bound : i < 2^64) (ptr : j.d.ptr q) :
    ∃ t, Exec doAt s t ∧ j.Result (if decide (i ∈ j.g.scope) then
      some (j.used,{j.g with ctx := j.g.ctx ++ [q]} :: j.rest) else none) t := by
  obtain ⟨_,start,state,value,cursor,unset,index⟩ := start_walk state value cursor index
  obtain ⟨_,loop,state,value,found⟩ :=
    walk_run (j.top live).1.chain state value cursor unset index bound
  obtain ⟨_,check,state,value⟩ := end_walk state value found
  obtain ⟨_,write,out⟩ := append_run state value
  exact ⟨_, .seq start (.seq loop (.seq check write)),
    out_replace out (j.append_local q) (fun _ => ⟨live,append_ram live ptr⟩)⟩

/-- The global counter increments even on a mismatch. Only the successful
path is allowed to continue with its new link. -/
theorem generalize_run (live : j.live = true) (state : j.Active true s) (value : s.regs 18 = q)
    (cursor : s.regs 19 = leader j.g.scope) (index : s.regs 23 = i)
    (bound : i < 2^64) (ptr : j.d.ptr q) :
    ∃ t, Exec doGeneralize s t ∧ j.Result (if decide (i = j.used+1) then
      some (j.used+1,⟨q,j.g.ctx,(j.used+1)::j.g.scope⟩ :: j.rest) else none) t := by
  suffices ∃ t, Exec doGeneralize s t ∧
      j.Out (decide (i = j.used+1)) j.addr (j.used+1) (j.generalizeMem q) t by
    obtain ⟨_,e,out⟩ := this
    exact ⟨_,e,out_replace out (j.generalize_local q) (fun _ => ⟨live,generalize_ram live ptr⟩)⟩
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,_,_,_,r26⟩ := state
  have := j.bounds
  have inc : plus j.used 1 = j.used+1 := small (by omega)
  have addr : plus 80000 (j.used+1) = 80000+(j.used+1) := small (by omega)
  have cmp := compare_zero bound (show j.used+1 < 2^64 by omega)
  apply wp_exec
  simp [doGeneralize, wp, ready, window, act, execB, addI, subI, li, nop, stI,
    Out, Control, generalizeMem, *]
  split <;> simp_all <;> omega

end Job
end FormLang.Stage2.LogicGuest
