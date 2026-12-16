import FormLang.Stage2.TermSweepGuestScan

/-!
# `unmark`, `roots` and the reverse `trace` in the named term checker

These simulations identify the *entire* memory with each concrete fold.
Only the two loop sizes need to be positive at this stage. No cleanliness,
root validity, alias or row-shape hypothesis is needed for the simulation.
-/
namespace FormLang.Stage2.TermGuest.Sweep
open TermMemo TermCompact

variable {s : St} {n i k : Nat}

theorem node_test (node : s.regs R.node = addr i) (heap : s.regs R.heap = addr n) :
    decide (s.regs R.node + 6 < s.regs R.heap) = true ↔ i+1 < n := by
  rw [decide_eq_true_eq, node, heap, addr_next, addr_lt]

theorem root_test (p : s.regs R.p = root i) (arg : s.regs R.arg = root k) :
    decide (s.regs R.p + 1 < s.regs R.arg) = true ↔ i+1 < k := by
  rw [decide_eq_true_eq,p,arg,root_next]
  exact Nat.add_lt_add_iff_left

private theorem unmark_run (heap : s.regs R.heap = addr n) (node : s.regs R.node = addr 0)
    (pos : 0 < n) :
    ∃ t, Run B.unmark s B.roots t ∧ Frame s t ∧ t.regs R.heap = addr n ∧
      t.regs R.p = root 0 ∧ t.regs R.arg = root (s.regs R.globals + s.regs R.globals) ∧
      t.mem = unmark s.mem n := by
  let I (i : Nat) (u : St) := Frame s u ∧ u.regs R.heap = addr n ∧
    u.regs R.node = addr i ∧ u.mem = unmark s.mem i
  have loop : ∃ t, Run B.unmark s (B.unmark.drop 3) t ∧ I n t := by
    refine scan I pos ⟨.refl,heap,node,rfl⟩ ?_
    rintro i u _ ⟨fr,top,atNode,mem⟩
    let v := setReg (store u (u.regs R.node+3) 0) R.node (u.regs R.node+6)
    refine ⟨v,.store (.assign (test (l := .unmark) (node_test atNode top))),
      fr.trans sweepFrame%,top,?_,?_⟩
    · change u.regs R.node + 6 = _
      rw [atNode,addr_next]
    · change Isa.upd u.mem (u.regs R.node+3) 0 = _
      rw [mem,atNode,unmark]; rfl
  obtain ⟨u,path,fr,top,_,mem⟩ := loop
  let v := setReg (setReg u R.p 10000) R.arg (10000+u.regs R.globals+u.regs R.globals)
  refine ⟨v,path.trans (.assign (.assign (.label .refl))),
    fr.trans sweepFrame%,top,rfl,?_,mem⟩
  change 10000+u.regs R.globals+u.regs R.globals = _
  rw [fr.globals,Nat.add_assoc]; rfl

private theorem roots_run (heap : s.regs R.heap = addr n) (p : s.regs R.p = root 0)
    (arg : s.regs R.arg = root k) (pos : 0 < k) :
    ∃ t, Run B.roots s B.trace t ∧ Frame s t ∧ t.regs R.heap = addr n ∧
      t.regs R.node = addr n ∧ t.regs R.arg = root k ∧ t.mem = seed s.mem k := by
  let I (i : Nat) (u : St) := Frame s u ∧ u.regs R.heap = addr n ∧
    u.regs R.p = root i ∧ u.regs R.arg = root k ∧ u.mem = seed s.mem i
  have loop : ∃ t, Run B.roots s (B.roots.drop 4) t ∧ I k t := by
    refine scan I pos ⟨.refl,heap,p,arg,rfl⟩ ?_
    rintro i u _ ⟨fr,top,ptr,stop,mem⟩
    let a := u.mem (u.regs R.p)
    let v := setReg (store (setReg u R.node a) (a+3) 1) R.p (u.regs R.p+1)
    refine ⟨v,.assign (.store (.assign (test (l := .roots) (root_test ptr stop)))),
      fr.trans sweepFrame%,top,?_,stop,?_⟩
    · change u.regs R.p + 1 = _
      rw [ptr,root_next]
    · change Isa.upd u.mem (u.mem (u.regs R.p)+3) 1 = _
      rw [mem,ptr,seed]
  obtain ⟨u,path,fr,top,_,stop,mem⟩ := loop
  exact ⟨setReg u R.node (u.regs R.heap),path.trans (.assign (.label .refl)),
    fr.trans sweepFrame%,top,top,stop,mem⟩

/-- Each visit uses the memory as of that iteration. In the composite
case both children are loaded before either child is marked. -/
private theorem visit_run (node : s.regs R.node = addr (i+1)) :
    ∃ t, Run B.trace s B.older t ∧ Frame s t ∧ t.regs R.heap = s.regs R.heap ∧
      t.regs R.arg = s.regs R.arg ∧ t.regs R.node = addr i ∧ t.mem = visit s.mem i := by
  let u := setReg s R.node (addr i)
  have prev : s.regs R.node - 6 = addr i := by rw [node,← addr_next,Nat.add_sub_cancel]
  have down : Run B.trace s (B.trace.drop 1) u := by
    refine .assign ?_
    change Run _ (setReg s R.node (s.regs R.node-6)) _ _
    rw [prev]; exact .refl
  by_cases dead : s.mem (link i) = 0
  · refine ⟨u,down.trans (.yes (decide_eq_true dead) .refl),sweepFrame%,rfl,rfl,rfl,?_⟩
    rw [visit,ite_eq_left dead]; rfl
  by_cases leaf : s.mem (addr i) < 2
  · refine ⟨u,down.trans (.no (decide_eq_false dead) (.yes (decide_eq_true leaf) .refl)),
      sweepFrame%,rfl,rfl,rfl,?_⟩
    rw [visit,ite_eq_right dead,ite_eq_left leaf]; rfl
  let a := s.mem (addr i + 1)
  let b := s.mem (addr i + 2)
  let v := store (store (setReg (setReg u R.a a) R.b b) (a+3) 1) (b+3) 1
  refine ⟨v,down.trans ?_,sweepFrame%,rfl,rfl,rfl,?_⟩
  · exact .no (decide_eq_false dead) (.no (decide_eq_false leaf)
      (.assign (.assign (.store (.store (.label .refl))))))
  · rw [visit,ite_eq_right dead,ite_eq_right leaf]; rfl

private theorem trace_run (node : s.regs R.node = addr n) (pos : 0 < n) :
    ∃ t, Run B.trace s B.move t ∧ Frame s t ∧ t.regs R.heap = s.regs R.heap ∧
      t.regs R.arg = s.regs R.arg ∧ t.regs R.node = addr 0 ∧
      t.regs R.p = addr 0 ∧ t.mem = trace n s.mem := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨u,path,fr,heap,arg,prev,mem⟩ := visit_run node
    rw [trace,← mem]
    by_cases more : 0 < n
    · have hit : u.regs R.node > 2600000 := by rw [prev]; unfold addr; omega
      obtain ⟨v,tail,fr',heap',arg',endNode,p,out⟩ := ih prev more
      exact ⟨v,path.trans (.yes (decide_eq_true hit) tail),fr.trans fr',heap'.trans heap,
        arg'.trans arg,endNode,p,out⟩
    · have eq : n = 0 := by omega
      subst n
      have miss : ¬u.regs R.node > 2600000 := by rw [prev]; decide
      exact ⟨setReg u R.p 2600000,path.trans (.no (decide_eq_false miss) (.assign (.label .refl))),
        fr.trans sweepFrame%,heap,arg,prev,rfl,rfl⟩

/-- `arg` remains the one-past-global cursor until relocation. -/
theorem mark_run {g : Nat} (heap : s.regs R.heap = addr n) (node : s.regs R.node = addr 0)
    (globals : s.regs R.globals = g) (pos : 0 < n) (roots : 0 < g) :
    ∃ t, Run B.unmark s B.move t ∧ Frame s t ∧ t.regs R.heap = addr n ∧
      t.regs R.arg = root (g+g) ∧ t.regs R.node = addr 0 ∧ t.regs R.p = addr 0 ∧
      t.mem = mark s.mem n g := by
  obtain ⟨u,clear,fr,top,p,arg,mem⟩ := unmark_run heap node pos
  rw [globals] at arg
  obtain ⟨v,seeded,fr',top',start,stop,mem'⟩ := roots_run top p arg (by omega)
  obtain ⟨t,seen,fr'',top'',stop',last,dest,out⟩ := trace_run start pos
  refine ⟨t,clear.trans (seeded.trans seen),fr.trans (fr'.trans fr''),top''.trans top',
      stop'.trans stop,last,dest,?_⟩
  rw [out,mem',mem,mark]

end FormLang.Stage2.TermGuest.Sweep
