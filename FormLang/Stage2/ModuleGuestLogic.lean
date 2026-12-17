import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ModuleGuestContract
import FormLang.Stage2.ModuleGuestLogicScan
import FormLang.Stage2.ModuleGuestLogicGoal

/-! # Expansion of module.form logic jobs

The actual `uses_start` to `next` path saves the payload base, resolves
only earlier goals through the marked trie, publishes this theorem, and
writes the exact planned payload. The argument is parametric in the trie
implementation and concerns named guest paths, not native execution. -/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {trie : TrieAPI} {prior : List Decl} {n xs ys : Cells} {p : Logic} {gs : List Cells}
  {s t u : St}

private def initialized (s : St) : St :=
  let a := setReg (setReg s R.uses 0) R.cut (s.regs R.split - s.regs R.target)
  setReg (store a 5005 (s.regs R.out)) R.p (s.regs R.proof)

private theorem start_run (s : St) : Run B.uses_start s B.proof_space (initialized s) :=
  .assign (.assign (.store (.assign (.label .refl))))

private theorem scratch (s : St) : Wrote s (initialized s) 5005 [s.regs R.out] := Wrote.one rfl

private theorem scratch_table (s : St) : TableFrame s (initialized s) :=
  (scratch s).table rfl (by decide) (by simp)

private theorem lookup (marked : trie.Marked prior n (s.regs R.name) s)
    (src : LogicSlice p s) (limit : s.regs R.stop ≤ 9286433) (deps : Dependencies prior p.uses gs)
    (fit : fits p gs) (lo : 1048576 ≤ s.regs R.out)
    (room : s.regs R.out + (gs.flatMap premise).length ≤ 2097152) :
    ∃ t, Scanned gs p.tactics (initialized s) t := by
  obtain ⟨args,data,len,cmd⟩ := src.script
  have pos : 8500000 ≤ s.regs R.proof := by
    have a := src.lo; have b := src.split; have c := src.hi; omega
  have words : Slice (initialized s) R.p (join (args.splitOn 59)) := by
    rw [join,List.intercalate_splitOn]
    exact ⟨(scratch s).keep (b := s.regs R.proof) data (.inr (by simp; omega)),pos,len⟩
  have cut : (initialized s).regs R.cut = p.goal.length := by
    change s.regs R.split - s.regs R.target = _
    rw [src.split]; omega
  have mark := trie.marked_frame marked (scratch_table s)
  exact scan mark cmd deps words limit (by rw [cut]; exact fit.2)
    (by change 0 + gs.length < 8192; simpa using fit.1) lo room

private theorem at_goal (src : LogicSlice p s) (limit : s.regs R.stop ≤ 9286433)
    (h : Scanned gs p.tactics (initialized s) t) (hi : t.regs R.out ≤ 2097152) : AtGoal p gs t := by
  have target : t.regs R.target = s.regs R.target := h.emit.fixed.target
  have split : t.regs R.split = s.regs R.split := h.emit.fixed.split
  have lo := src.lo
  have goal := (scratch s).keep src.goal (.inr (by simp; omega))
  obtain ⟨_,_,len,_⟩ := src.script
  have before := src.hi
  refine ⟨by rw [target]; exact h.emit.keep goal lo hi,src.nonempty,by rwa [target],
    by rw [split,target,src.split],by omega,h.slice,h.nonempty,?_⟩
  rw [h.uses]; exact Nat.zero_add gs.length

/-- Join the two contiguous output segments across the non-contiguous
publication stores. The frame even covers unused cells of the output arena. -/
private theorem merge (a : Emit (initialized s) u xs) (b : Emit (published u) t ys)
    (node : 3700000 ≤ u.regs R.name) (endNode : u.regs R.name + 6 ≤ 8500000)
    (hi : u.regs R.out ≤ 2097152) :
    t.regs R.out = s.regs R.out + (xs ++ ys).length ∧ At t.mem (s.regs R.out) (xs ++ ys) ∧
      ∀ k, k ≠ 5005 → (k < 3700000 ∨ 8500000 ≤ k) →
        (k < s.regs R.out ∨ t.regs R.out ≤ k) → t.mem k = s.mem k := by
  have left : Wrote (initialized s) u (s.regs R.out) xs := a.wrote
  have right : Wrote (published u) t (u.regs R.out) ys := b.wrote
  have out : u.regs R.out = s.regs R.out + xs.length := a.out
  have last : t.regs R.out = u.regs R.out + ys.length := b.out
  have mid := published_write u
  have first := mid.keep left.data (.inl (by omega))
  refine ⟨by rw [last,out,List.length_append,Nat.add_assoc],?_,?_⟩
  · rw [At_append,←out]
    exact ⟨right.keep first (.inl (Nat.le_of_eq out.symm)),right.data⟩
  · intro k away off outside
    have gap : k < u.regs R.name + 4 ∨ u.regs R.name + 4 + 2 ≤ k := by omega
    rw [right.frame k (by omega),mid.frame k gap,left.frame k (by omega),
      (scratch s).frame k (by rw [List.length_singleton]; omega)]

/-- Construct the slot-16 expansion path from the source and prior trie,
without assuming any contents of the result or scratch cell 5005. -/
theorem api (trie : TrieAPI) : LogicAPI trie where
  run := by
    intro prior n p gs s line marked node endNode src limit deps fit cap lo room
    rw [payload_eq,List.length_append] at cap room
    obtain ⟨u,h⟩ := lookup marked src limit deps fit lo (by omega)
    have out : u.regs R.out = s.regs R.out + (gs.flatMap premise).length := h.emit.out
    have hi : u.regs R.out ≤ 2097152 := by omega
    have name : u.regs R.name = s.regs R.name := h.emit.fixed.name
    have a : 3700000 ≤ u.regs R.name := by rwa [name]
    have b : u.regs R.name + 6 ≤ 8500000 := by rwa [name]
    have saved : u.mem 5005 = s.regs R.out := by
      rw [h.emit.wrote.frame _ (.inl (show 5005 < s.regs R.out by omega))]
      exact (At_cons.mp (scratch s).data).1
    have mark : trie.Marked prior n (u.regs R.name) u := by
      rw [name]
      exact trie.marked_frame marked ((scratch_table s).trans
        (h.emit.table lo hi))
    obtain ⟨t,path,live,wr⟩ := finish line mark a b (at_goal src limit h hi)
      (by omega) (by omega) (by omega)
    obtain ⟨cursor,payload,frame⟩ := merge h.emit wr a b hi
    rw [←List.append_assoc,←payload_eq] at cursor payload
    rw [List.length_append,List.length_singleton,←Nat.add_assoc] at cursor
    exact ⟨t,(start_run s).trans (h.run.trans path),live,cursor,payload,
      wr.fixed.mode.trans h.emit.fixed.mode,wr.fixed.stop.trans h.emit.fixed.stop,
      wr.fixed.names.trans h.emit.fixed.names,wr.fixed.terms.trans h.emit.fixed.terms,
      fun k away off outside => frame k away off (by rwa [cursor])⟩

end FormLang.Stage2.ModuleGuest.Expansion
