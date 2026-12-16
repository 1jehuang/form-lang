import FormLang.Stage2.LogicGuestScope

/-! Universal dispatch: the tag, 1-based table bounds and prior verdict
are checked before either the table or the scope head is read. A universal
may have an empty table. No check is delegated to a logical oracle. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost.Stage1 AffineGuest LogicCheck
namespace Job
variable {j : Job} {s : MSt} {op h i p tag tab size q r : Nat} {v : Bool}

private def checkTag : Stmt :=
  li 19 3 ⨾ subI 20 15 19 ⨾ subI 21 19 15 ⨾ addI 20 20 21 ⨾ .ifz 20 nop (li 3 0)

private def checkIndex : Stmt := .ifz 23 (li 3 0) nop ⨾ subI 20 23 18 ⨾ .ifz 20 nop (li 3 0)

private theorem check_tag (state : j.Loaded v p tag tab size i s) (flag : s.regs 24 = r)
    (bound : tag < 2^64) :
    ∃ t, Exec checkTag s t ∧ j.Loaded (v && decide (tag = 3)) p tag tab size i t ∧ t.regs 24 = r := by
  obtain ⟨⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩,r14,r15,r17,r18,r23⟩ := state
  have cmp := compare_zero bound (by decide : 3 < 2^64)
  apply wp_exec
  simp [checkTag, wp, ready, act, execB, li, subI, addI, nop, Loaded, Active, Out, Control, *]
  split <;> simp_all

private theorem check_index (state : j.Loaded v p tag tab size i s) (flag : s.regs 24 = r) :
    ∃ t, Exec checkIndex s t ∧ j.Active (v && decide (0 < i ∧ i ≤ size)) t ∧
      t.regs 17 = tab ∧ t.regs 23 = i ∧ t.regs 24 = r := by
  obtain ⟨⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩,_,_,r17,r18,r23⟩ := state
  apply wp_exec
  simp [checkIndex, wp, ready, act, execB, li, subI, nop, Active, Out, Control,
    Nat.sub_eq_zero_iff_le, *]
  by_cases hz : i = 0
  · simp [hz]
  · have pos : 0 < i := by omega
    by_cases hi : i ≤ size <;> simp [hz,pos,hi]

private theorem read_instance (live : j.live = true) (state : j.Active true s)
    (table : s.regs 17 = tab) (index : s.regs 23 = i) (flag : s.regs 24 = r)
    (hit : word j.d.frame (tab + (i-1)) = some q) :
    ∃ t, Exec readInstance s t ∧ j.Active true t ∧ t.regs 18 = q ∧
      t.regs 19 = leader j.g.scope ∧ t.regs 23 = i ∧ t.regs 24 = r-1 := by
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩ := state
  obtain ⟨bound,read,_⟩ := read_word j.d j.ram.input hit
  have cursor := (j.top live).1.start
  have addr : plus tab (i-1) = tab + (i-1) := small (by unfold window at bound; omega)
  have scope : 50000 + j.addr < window := by have := j.bounds; unfold window; omega
  apply wp_exec
  simp [readInstance, wp, ready, act, execB, subI, addI, ldI, Active, Out, Control, *]

private theorem instance_eq {w : Frame} (node : triple w p = some (tag,tab,size)) :
    instanceAt w p i = if tag = 3 ∧ 0 < i ∧ i ≤ size then word w (tab + (i-1)) else none := by
  rw [instanceAt,node]
  split <;> simp_all

private def enabled (v : Bool) (tag i size : Nat) :=
  v && decide (tag = 3) && decide (0 < i ∧ i ≤ size)

private def specialize (j : Job) (op i q : Nat) : Option (Nat × List Goal) :=
  if op = 6 then
    if decide (i = j.used+1) then some (j.used+1,⟨q,j.g.ctx,(j.used+1)::j.g.scope⟩ :: j.rest)
    else none
  else if decide (i ∈ j.g.scope) then some (j.used,{j.g with ctx := j.g.ctx ++ [q]} :: j.rest)
  else none

private theorem universal_next (which : op = 6 ∨ op = 7)
    (node : triple j.d.frame (j.selected op h) = some (tag,tab,size)) :
    j.next (if op = 6 then .generalize i else .atIndex h i) =
      if enabled (j.pass op h) tag i size then
        (word j.d.frame (tab + (i-1))).bind (specialize j op i) else none := by
  rcases which with rfl | rfl
  · change triple j.d.frame j.g.target = some (tag,tab,size) at node
    simp only [next, ↓reduceIte, step, instance_eq node, enabled, pass]
    by_cases valid : tag = 3 ∧ 0 < i ∧ i ≤ size
    · obtain ⟨rfl,lo,hi⟩ := valid
      cases j.live <;> cases word j.d.frame (tab+(i-1)) <;>
        by_cases fresh : i = j.used+1 <;> simp [specialize,lo,hi,fresh]
      split <;> rfl
    · simp [valid, and_assoc]
  · change triple j.d.frame (j.hypPtr h) = some (tag,tab,size) at node
    unfold hypPtr at node
    simp [next, step, enabled, pass, hypPass]
    cases j.live <;> cases hit : hyp j.g.ctx h <;> simp [hit] at node ⊢
    rw [instance_eq node]
    cases word j.d.frame (tab+(i-1)) <;> split <;> simp_all [specialize]

theorem universal_run (ins : j.Inspected op h i tag tab size s) (which : op = 6 ∨ op = 7)
    (flag : s.regs 24 = op - 5) :
    ∃ t, Exec universal s t ∧ j.Result (j.next (if op = 6 then .generalize i else .atIndex h i)) t := by
  obtain ⟨state,_,node⟩ := ins
  rw [universal_next which node]
  obtain ⟨_,_,_,_,tagWord,_,sizeWord⟩ := read_triple j.d j.ram.input node
  obtain ⟨_,tagRun,tagged,flag⟩ := check_tag state flag tagWord
  obtain ⟨t,indexRun,checked,table,index,flag⟩ := check_index tagged flag
  have test : Exec universalTest s t := tagRun.join indexRun
  change j.Active (enabled (j.pass op h) tag i size) t at checked
  cases ok : enabled (j.pass op h) tag i size with
  | false =>
    rw [ok] at checked
    have bad : t.regs 3 = 0 := checked.1.1.2.2.1
    exact ⟨_,test.join (.zero bad (exec_nop _)),bad,checked.1.2.symm ▸ j.ram.input⟩
  | true =>
    rw [ok] at checked
    have good : t.regs 3 ≠ 0 := by rw [checked.1.1.2.2.1]; decide
    simp only [enabled, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨pass,rfl⟩,pos,le⟩ := ok
    have live := j.pass_live pass
    obtain ⟨q,hit,ptr⟩ := j.d.arena.row (j.selected_valid op h) node pos le
    obtain ⟨_,read,loaded,value,cursor,idx,branch⟩ := read_instance live checked table index flag hit
    rw [hit, Option.bind_some]
    rcases which with rfl | rfl
    · obtain ⟨_,gen,result⟩ := generalize_run live loaded value cursor idx (by omega) ptr
      exact ⟨_,test.join (.nonzero good (read.join (.zero branch gen))),result⟩
    · obtain ⟨_,atOp,result⟩ := at_run live loaded value cursor idx (by omega) ptr
      exact ⟨_,test.join (.nonzero good (read.join (.nonzero (by rw [branch]; decide) atOp))),result⟩

end Job
end FormLang.Stage2.LogicGuest
