import FormLang.Stage2.LogicParserGuestPool

/-! Actual `lookup_name`, `sibling`, `new_name` execution. The search
starts at the child pointer or at word 5000. The induction measure is
physical heap distance, not a bound on the number or length of names. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes)

variable {s t : St} {a f g : Names} {w : Bytes} {c : Nat}

structure Found (s t : St) (a f g : Names) (w : Bytes) : Prop where
  pool : Pool t.mem (t.regs R.heap) g a
  ext : Extends f g
  frame : Below s.mem t.mem
  heap : t.regs R.heap ≤ s.regs R.heap + 5
  live : g w ≠ 0
  name : t.regs R.name = g w
  pc : t.regs R.pc = s.regs R.pc
  tok : t.regs R.tok = s.regs R.tok
  start : t.regs R.start = s.regs R.start
  key : t.regs R.key = s.regs R.key

private def freshNode (s : St) : St :=
  let h := s.regs R.heap
  {setReg (setReg s R.name h) R.heap (h + 5) with
    mem := allocate s.mem (s.regs R.p) h (s.regs R.ch)}

private theorem new_name (s : St) : Run B.new_name s B.child (freshNode s) :=
  .assign (.assign (.store (.store (.store (.store (.store (.label .refl)))))))

private def advance (s : St) : St :=
  let p := s.regs R.name + 1
  setReg (setReg s R.p p) R.name (s.mem p)

private theorem skip_sibling (someName : s.regs R.name ≠ 0)
    (other : s.mem (s.regs R.name) ≠ s.regs R.ch) : Run B.sibling s B.sibling (advance s) :=
  .no (decide_eq_false someName) (.no (decide_eq_false other) (.assign (.assign (.jump .refl))))

private theorem sibling {s : St} (pool : Pool s.mem (s.regs R.heap) f a)
    (room : s.regs R.heap + 5 ≤ 4310720) (l : Link f w (s.regs R.p))
    (loaded : s.regs R.name = s.mem (s.regs R.p))
    (ahead : f (s.regs R.ch :: w) ≠ 0 → s.regs R.p < f (s.regs R.ch :: w)) :
    ∃ t g, Run B.sibling s B.child t ∧ Found s t a f g (s.regs R.ch :: w) := by
  by_cases empty : s.regs R.name = 0
  · have tail : s.mem (s.regs R.p) = 0 := loaded.symm.trans empty
    have miss : f (s.regs R.ch :: w) = 0 := by
      by_cases live : f (s.regs R.ch :: w) = 0
      · exact live
      have := pool.trie.complete l (ahead live); omega
    obtain ⟨fresh,frame⟩ := pool.fresh l tail miss room
    have nz : s.regs R.heap ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) pool.trie.base)
    refine ⟨freshNode s,_,.yes (decide_eq_true empty) (new_name s),
      fresh, put_extends miss,frame,Nat.le_refl _,?_,put_same.symm,rfl,rfl,rfl,rfl⟩
    rw [put_same]; exact nz
  have next : s.mem (s.regs R.p) ≠ 0 := loaded ▸ empty
  obtain ⟨lt,edge⟩ := pool.trie.sound l next
  rw [← loaded] at lt edge
  have live : f (s.mem (s.regs R.name) :: w) ≠ 0 := edge ▸ empty
  by_cases hit : s.mem (s.regs R.name) = s.regs R.ch
  · rw [hit] at live edge
    exact ⟨s,f,.no (decide_eq_false empty) (.yes (decide_eq_true hit) .refl),
      pool,Extends.refl,Below.refl,by omega,live,edge,rfl,rfl,rfl,rfl⟩
  have l' : Link f w ((advance s).regs R.p) := by
    change Link f w (s.regs R.name + 1)
    rw [edge]
    exact .next live
  have ahead' : f (s.regs R.ch :: w) ≠ 0 → s.regs R.name + 1 < f (s.regs R.ch :: w) := by
    intro target
    have upper := (pool.trie.complete l (ahead target)).2
    have ne : f (s.mem (s.regs R.name) :: w) ≠ f (s.regs R.ch :: w) :=
      fun eq => hit (List.cons.inj (pool.trie.inj live eq)).1
    have := pool.trie.bounds live
    have := pool.trie.bounds target
    omega
  obtain ⟨t,g,path,found⟩ := sibling (s := advance s) pool room l' rfl ahead'
  exact ⟨t,g,(skip_sibling empty hit).trans path,found.pool,found.ext,found.frame,found.heap,
    found.live,found.name,found.pc,found.tok,found.start,found.key⟩
termination_by s.regs R.heap - s.regs R.p
decreasing_by
  change s.regs R.heap - (s.regs R.name + 1) < s.regs R.heap - s.regs R.p
  have := l.range pool.trie
  omega

/-- Both hits and misses. A hit gives precisely the old address and a
miss necessarily allocates an address of a distinct spelling. -/
theorem lookup_name (pool : Pool s.mem (s.regs R.heap) f a)
    (room : s.regs R.heap + 5 ≤ 4310720) (l : Link f w (s.regs R.p))
    (first : s.regs R.p = 5000 ∨ s.regs R.p = f w + 2) :
    ∃ t g, Run B.lookup_name s B.child t ∧ Found s t a f g (s.regs R.ch :: w) := by
  let r := setReg s R.name (s.mem (s.regs R.p))
  obtain ⟨t,g,path,found⟩ := sibling (s := r) pool room l rfl
    (fun live => pool.trie.start live l first)
  exact ⟨t,g,.assign (.label path),found.pool,found.ext,found.frame,found.heap,
    found.live,found.name,found.pc,found.tok,found.start,found.key⟩

end FormLang.Stage2.LogicParserGuest
