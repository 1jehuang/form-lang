import FormLang.Stage2.TermSweepGuestMark

/-!
# Actual forwarding, copying and relocation in `term.form`

The two partial folds are simulated turn by turn, including every guest
bounds check. The public theorem obtains their success from the invariant
on the *old* heap alone. The resulting memory is at the precise cut after
clearing heads 9900 and 9901 but before linking any row.
-/
namespace FormLang.Stage2.TermGuest.Sweep
open TermMemo TermCompact

variable {s : St} {n i g k p : Nat} {m z : Mem}

/-- The `+5` read uses the state after the store to `p+2`. It need not
be commuted past the stores, even when the row moves to its own address. -/
private theorem copy_run {x : Data} (node : s.regs R.node = addr i)
    (tag : s.regs R.tag = x.tag) (a : s.regs R.a = x.a) (b : s.regs R.b = x.b) :
    Run B.moved s B.skip_move
      (setReg {s with mem := moved s.mem i (s.regs R.p) x} R.p (s.regs R.p+6)) := by
  unfold moved link
  rw [← node,← tag,← a,← b]
  exact .store (.store (.store (.store (.store (.assign (.label .refl))))))

private theorem move_one {out : Mem × Nat} (node : s.regs R.node = addr i)
    (step : moveOne i s.mem (s.regs R.p) = some out) :
    ∃ t, Run B.move s B.skip_move t ∧ Frame s t ∧ t.regs R.heap = s.regs R.heap ∧
      t.regs R.arg = s.regs R.arg ∧ t.regs R.node = addr i ∧ t.mem = out.1 ∧
      t.regs R.p = out.2 := by
  have read : s.mem (s.regs R.node+3) = s.mem (link i) := by rw [node]; rfl
  rw [moveOne] at step
  split at step
  · rename_i dead
    cases step
    exact ⟨s,.yes (decide_eq_true (read.trans dead)) .refl,.refl,rfl,rfl,node,rfl,rfl⟩
  rename_i live
  obtain ⟨x,fieldsOK,rfl⟩ := Option.map_eq_some_iff.mp step
  let d := row s.mem i
  let u := setReg (setReg (setReg s R.tag d.tag) R.a d.a) R.b d.b
  have load : Run B.move s (B.move.drop 4) u := by
    unfold u d row
    rw [← node]
    exact .no (decide_eq_false (mt (read.symm.trans ·) live)) (.assign (.assign (.assign .refl)))
  rw [fields] at fieldsOK
  split at fieldsOK
  · rename_i leaf
    cases fieldsOK
    have copy := copy_run (s := u) (x := d) node rfl rfl rfl
    exact ⟨_,load.trans (.yes (decide_eq_true leaf) copy),sweepFrame%,rfl,rfl,node,rfl,rfl⟩
  rename_i pair
  dsimp only at fieldsOK
  split at fieldsOK <;> try contradiction
  rename_i alo
  split at fieldsOK <;> try contradiction
  rename_i blo
  split at fieldsOK <;> try contradiction
  rename_i ahi
  split at fieldsOK <;> try contradiction
  rename_i bhi
  cases fieldsOK
  let a := s.mem (d.a+3)
  let b := s.mem (d.b+3)
  let v := setReg (setReg u R.a a) R.b b
  have fwd : Run (B.move.drop 4) u B.moved v := by
    exact .no (decide_eq_false pair) (.assign (.assign
      (.no (decide_eq_false alo) (.no (decide_eq_false blo)
      (.no (decide_eq_false ahi) (.no (decide_eq_false bhi) (.label .refl)))))))
  have copy := copy_run (s := v) (x := {d with a,b}) node rfl rfl rfl
  exact ⟨_,load.trans (fwd.trans copy),sweepFrame%,rfl,rfl,node,rfl,rfl⟩

/-- The guest compares against the old heap until the last source has
been considered. Only then does it set the new heap and watermark. -/
private theorem move_run (pos : 0 < n) (heap : s.regs R.heap = addr n)
    (node : s.regs R.node = addr 0) (dest : s.regs R.p = addr 0)
    (done : move s.mem n = some (m,p)) :
    ∃ t, Run B.move s B.relocate t ∧ Frame s t ∧ t.regs R.heap = p ∧
      t.regs R.arg = s.regs R.arg ∧ t.regs R.p = root 0 ∧
      t.mem = Isa.upd m 9902 (p+3600000) := by
  let I (i : Nat) (x : Mem × Nat) (u : St) := Frame s u ∧ u.regs R.heap = addr n ∧
    u.regs R.arg = s.regs R.arg ∧ u.regs R.node = addr i ∧ u.mem = x.1 ∧ u.regs R.p = x.2
  have loop : ∃ t, Run B.move s (B.skip_move.drop 2) t ∧ I n (m,p) t := by
    refine scanOption (move s.mem) (fun i x => moveOne i x.1 x.2) I pos
      (x := (s.mem,addr 0)) rfl ⟨.refl,heap,rfl,node,rfl,dest⟩ (fun _ => rfl) done ?_
    rintro i u x y _ ⟨fr,top,arg,atNode,mem,next⟩ step
    rw [← mem,← next] at step
    obtain ⟨v,path,fr',top',arg',atNode',mem',next'⟩ := move_one atNode step
    have bound := top'.trans top
    refine ⟨setReg v R.node (v.regs R.node+6),
      path.trans (.assign (test (l := .move) (node_test atNode' bound))),
      fr.trans (fr'.trans sweepFrame%),bound,arg'.trans arg,?_,mem',next'⟩
    change v.regs R.node + 6 = _
    rw [atNode',addr_next]
  obtain ⟨u,path,fr,_,arg,_,mem,next⟩ := loop
  let v := store (setReg u R.heap (u.regs R.p)) 9902 (u.regs R.p+3600000)
  refine ⟨setReg v R.p 10000,path.trans (.assign (.store (.assign (.label .refl)))),
    fr.trans sweepFrame%,next,arg,rfl,?_⟩
  change Isa.upd u.mem 9902 (u.regs R.p+3600000) = _
  rw [mem,next]

private theorem relocate_run (pos : 0 < k) (heap : s.regs R.heap = p)
    (arg : s.regs R.arg = root k) (start : s.regs R.p = root 0)
    (init : s.mem = Isa.upd m 9902 (p+3600000)) (done : relocate m p k = some z) :
    ∃ t, Run B.relocate s B.reindex t ∧ Frame s t ∧ t.regs R.heap = p ∧
      t.regs R.node = addr 0 ∧ t.regs R.op = 9 ∧ t.regs R.slots = 0 ∧
      t.mem = (reindex z 0).1 := by
  let I (i : Nat) (x : Mem) (u : St) := Frame s u ∧ u.regs R.heap = p ∧
    u.regs R.arg = root k ∧ u.regs R.p = root i ∧ u.mem = x
  have loop : ∃ t, Run B.relocate s (B.relocate.drop 7) t ∧ I k z t := by
    refine scanOption (relocate m p) (fun i x => relocateOne x p i) I pos
      (x := Isa.upd m 9902 (p+3600000)) rfl ⟨.refl,heap,arg,start,init⟩ (fun _ => rfl) done ?_
    rintro i u x y _ ⟨fr,top,stop,ptr,mem⟩ step
    rw [relocateOne,← mem,← top,← ptr] at step
    split at step <;> try contradiction
    rename_i lo
    split at step <;> try contradiction
    rename_i hi
    cases step
    let old := u.mem (u.regs R.p)
    let q := u.mem (old+3)
    let v := store (setReg (setReg u R.node old) R.q q) (u.regs R.p) q
    refine ⟨setReg v R.p (u.regs R.p+1),?_,fr.trans sweepFrame%,top,stop,?_,rfl⟩
    · exact .assign (.assign (.no (decide_eq_false lo) (.no (decide_eq_false hi)
        (.store (.assign (test (l := .relocate) (root_test ptr stop)))))))
    · change u.regs R.p + 1 = _
      rw [ptr,root_next]
  obtain ⟨u,path,fr,top,_,_,mem⟩ := loop
  let v := store (store u 9900 0) 9901 0
  let t := setReg (setReg (setReg v R.slots 0) R.op 9) R.node 2600000
  refine ⟨t,path.trans (.store (.store (.assign (.assign (.assign (.label .refl)))))),
    fr.trans sweepFrame%,top,rfl,rfl,rfl,?_⟩
  rw [← mem]; rfl

private theorem compact_parts (done : compact m n g = some (z,p)) :
    ∃ u, move (mark m n g) n = some (u,p) ∧ relocate u p (g+g) = some z := by
  unfold compact at done
  obtain ⟨⟨u,q⟩,moved,tail⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨v,relocated,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ⟨u,moved,relocated⟩

/-- No successful fold or checked pointer is a premise. The new input
witness in particular forces a positive reindex count. -/
theorem compact_run (input : Input s.mem n g) (heap : s.regs R.heap = addr n)
    (node : s.regs R.node = addr 0) (globals : s.regs R.globals = g) :
    ∃ t z k, Run B.unmark s B.reindex t ∧ Frame s t ∧
      compact s.mem n g = some (z,addr k) ∧ Input z k g ∧ t.regs R.heap = addr k ∧
      t.regs R.node = addr 0 ∧ t.regs R.op = 9 ∧ t.regs R.slots = 0 ∧
      t.mem = (reindex z 0).1 := by
  obtain ⟨z,done,graph⟩ := compact_spec input
  obtain ⟨m,moveOK,relocOK⟩ := compact_parts done
  obtain ⟨u,marking,fr,top,arg,src,dst,marked⟩ :=
    mark_run heap node globals input.pos input.nonempty
  conv at moveOK => lhs; rw [← marked]
  obtain ⟨v,moving,fr',top',arg',ptr,water⟩ := move_run input.pos top src dst moveOK
  obtain ⟨t,reloc,fr'',post⟩ := relocate_run (by have := input.nonempty; omega)
    top' (arg'.trans arg) ptr water relocOK
  exact ⟨t,z,_,marking.trans (moving.trans reloc),fr.trans (fr'.trans fr''),done,
    graph.input input,post⟩

end FormLang.Stage2.TermGuest.Sweep
