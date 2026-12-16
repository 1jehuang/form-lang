import FormLang.Stage2.LogicGuestRegisters

/-! Entry to the tactic dispatch, including all speculative reads after
a bad hypothesis or a tactic on the empty stack. In particular, the index
of a hypothesis is neither an offset into the DAG nor assumed in range. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost SelfHost.Stage1 AffineGuest LogicCheck

namespace Job
variable {j : Job} {s : MSt} {v : Bool} {op h k p tag a b : Nat}

private theorem read_step (start : j.Entry s)
    (tr : triple j.d.frame j.pc = some (op,h,k)) :
    ∃ t, Exec readStep s t ∧ j.Active j.live t ∧ t.regs 12 = op ∧ t.regs 13 = h ∧ t.regs 23 = k := by
  obtain ⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩ := start
  obtain ⟨span,cmd,arg,idx,_,_,_⟩ := read_triple j.d j.ram.input tr
  have cap := j.bounds.2.1
  unfold window at span
  have target := j.head.1.target
  have depth := j.head.1.depth
  apply wp_exec
  simp (disch := omega) [readStep, wp, ready, window, act, execB, ldI, addI, subI, li, nop,
    Active, Out, Control, small, j.sentinel, *]
  cases j.live <;> simp <;> omega

private theorem choose_run (state : j.Active j.live s)
    (cmd : s.regs 12 = op) (arg : s.regs 13 = h) (idx : s.regs 23 = k) (bound : op < 2^64) :
    ∃ t, Exec choose s t ∧ j.Active j.live t ∧ t.regs 12 = op ∧ t.regs 13 = h ∧ t.regs 23 = k ∧
      t.regs 14 = j.g.target ∧ (t.regs 15 = 0 ↔ op ≤ 1 ∨ op = 6) := by
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩ := state
  have copy : plus j.g.target 0 = j.g.target := small (j.ptr_bound j.head.1.valid)
  have cmp := compare_zero bound (by decide : 6 < 2^64)
  apply wp_exec
  simp [choose, wp, ready, act, execB, addI, subI, li, nop, Active, Out, Control, *]
  split <;> omega

private theorem hyp_none (miss : hyp j.g.ctx h = none) : h = 0 ∨ j.g.ctx.length < h := by
  cases h with
  | zero => exact .inl rfl
  | succ i =>
    rw [hyp, List.getElem?_eq_none_iff] at miss
    exact .inr (Nat.lt_succ_of_le miss)

/-- This covers both concrete register allocations, including the `mp`
read where the address register is also the load destination. -/
theorem read_hyp {r d i : Nat} (state : j.Active v s) (src : s.regs r = i)
    (alloc : (r = 13 ∧ d = 14) ∨ (r = 23 ∧ d = 16)) :
    ∃ t, Exec (getHyp r d) s t ∧ j.Active (j.hypPass v i) t ∧ t.regs d = j.hypPtr i ∧
      t.regs 12 = s.regs 12 ∧ t.regs 17 = s.regs 17 ∧ t.regs 18 = s.regs 18 ∧
      (r = 13 → t.regs 23 = s.regs 23) := by
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩ := state
  have sentinel := j.ram.zeroHyp
  have cap := j.bounds.2.2.1
  apply wp_exec
  cases hit : hyp j.g.ctx i with
  | none =>
    rcases hyp_none hit with rfl | hi
    · rcases alloc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [getHyp, wp, ready, act, execB, li, subI, addI, ldI, nop, Active, Out, Control,
          hypPass, hypPtr, plus, window, *]
    · have nz : i ≠ 0 := by omega
      have gt : i - j.g.ctx.length ≠ 0 := by omega
      rcases alloc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [getHyp, wp, ready, act, execB, li, subI, addI, ldI, nop, Active, Out, Control,
          hypPass, hypPtr, plus, window, *]
  | some x =>
    obtain ⟨pos,le,value,_⟩ := j.head.1.ctx.read hit
    have nz : i ≠ 0 := by omega
    have inRange : i - j.g.ctx.length = 0 := by omega
    have addr : plus 24000 i = 24000 + i := small (by omega)
    have safe : 24000 + i < window := by unfold window; omega
    rcases alloc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [getHyp, wp, ready, act, execB, li, subI, addI, ldI, nop, Active, Out, Control,
        hypPass, hypPtr, *]

private theorem select_run (state : j.Active j.live s)
    (cmd : s.regs 12 = op) (arg : s.regs 13 = h) (idx : s.regs 23 = k)
    (target : s.regs 14 = j.g.target) (test : s.regs 15 = 0 ↔ op ≤ 1 ∨ op = 6) :
    ∃ t, Exec (.ifz 15 nop (getHyp 13 14)) s t ∧ j.Active (j.pass op h) t ∧
      t.regs 12 = op ∧ t.regs 14 = j.selected op h ∧ t.regs 23 = k := by
  unfold pass selected
  split
  · exact ⟨_, .zero (test.mpr (by assumption)) (exec_nop _), state, cmd, target, idx⟩
  · rename_i other
    obtain ⟨_,e,out,ptr,c,_,_,i⟩ := read_hyp (d := 14) state arg (.inl ⟨rfl,rfl⟩)
    exact ⟨_, .nonzero (mt test.mp other) e, out, c.trans cmd, ptr, (i rfl).trans idx⟩

private theorem read_node (state : j.Active v s)
    (cmd : s.regs 12 = op) (ptr : s.regs 14 = p) (idx : s.regs 23 = k)
    (node : triple j.d.frame p = some (tag,a,b)) :
    ∃ t, Exec getNode s t ∧ j.Loaded v p tag a b k t ∧ t.regs 12 = op := by
  obtain ⟨⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r25⟩,mem⟩,r9,r10,r11,r26⟩ := state
  obtain ⟨span,left,mid,right,_,_,_⟩ := read_triple j.d j.ram.input node
  unfold window at span
  apply wp_exec
  simp (disch := omega) [getNode, wp, ready, window, act, execB, ldI, addI, Loaded, Active,
    Out, Control, small, *]
  omega

def fetch : Stmt := before readStep (before choose (.ifz 15 nop (getHyp 13 14) ⨾ getNode))

theorem fetch_run (start : j.Entry s) (tr : triple j.d.frame j.pc = some (op,h,k)) :
    ∃ t tag a b, Exec fetch s t ∧ j.Loaded (j.pass op h) (j.selected op h) tag a b k t ∧
      t.regs 12 = op ∧ triple j.d.frame (j.selected op h) = some (tag,a,b) := by
  obtain ⟨_,read,state,cmd,arg,idx⟩ := read_step start tr
  obtain ⟨_,_,_,_,bound,_,_⟩ := read_triple j.d j.ram.input tr
  obtain ⟨_,choose,state,cmd,arg,idx,goal,test⟩ := choose_run state cmd arg idx bound
  obtain ⟨_,select,state,cmd,ptr,idx⟩ := select_run state cmd arg idx goal test
  obtain ⟨tag,a,b,node⟩ := j.d.arena.node (j.selected_valid op h)
  obtain ⟨_,load,done,opEq⟩ := read_node state cmd ptr idx node
  exact ⟨_,tag,a,b,read.join (choose.join (.seq select load)),done,opEq,node⟩

end Job
end FormLang.Stage2.LogicGuest
