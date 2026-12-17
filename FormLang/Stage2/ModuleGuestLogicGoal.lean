import FormLang.Stage2.ModuleGuestLogicBody

/-! At `goal`, and only after all lookups, publish the original target
slice. The final link calculation is exactly the end of the expanded
payload *before* the terminator. This accounts for the strict arena test. -/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure AtGoal (p : Logic) (gs : List Cells) (s : St) : Prop where
  goal : At s.mem (s.regs R.target) p.goal
  nonempty : p.goal ≠ []
  lo : 8500000 ≤ s.regs R.target
  split : s.regs R.split = s.regs R.target + p.goal.length
  bound : s.regs R.split ≤ 9286434
  script : Slice s R.proof p.tactics
  tactics : p.tactics ≠ []
  count : s.regs R.uses = gs.length

variable {s t : St} {trie : TrieAPI} {prior : List Decl} {n : Cells} {gs : List Cells} {p : Logic}

def published (s : St) : St :=
  store (store s (s.regs R.name + 4) (s.regs R.target)) (s.regs R.name + 5) (s.regs R.split)

theorem published_write (s : St) : Wrote s (published s) (s.regs R.name + 4)
    [s.regs R.target,s.regs R.split] :=
  wrote_burst s (s.regs R.name + 4) [s.regs R.target,s.regs R.split]

private def estimate (s : St) : St :=
  let twice := s.regs R.uses + s.regs R.uses
  let six := twice + twice + twice
  let endPos := s.regs R.out + six + s.regs R.split - s.regs R.target + s.regs R.stop - s.regs R.proof + 1
  setReg (setReg (setReg (published s) R.link twice) R.link six) R.link endPos

private def prepared (s : St) : St := setReg (estimate s) R.p (s.regs R.target)

private theorem link_eq (src : AtGoal p gs s) :
    (estimate s).regs R.link = s.regs R.out + (body p gs).length := by
  let twice := s.regs R.uses + s.regs R.uses
  change s.regs R.out + (twice + twice + twice) + s.regs R.split - s.regs R.target +
    s.regs R.stop - s.regs R.proof + 1 = _
  rw [body_length,src.split,←src.script.stop]
  unfold twice
  rw [src.count]; omega

private theorem publish_run (src : AtGoal p gs s) (node : 3700000 ≤ s.regs R.name)
    (cap : s.regs R.out + (body p gs).length ≤ s.mem 5005 + 262144)
    (hi : s.regs R.out + (body p gs).length + 1 ≤ 2097152) :
    Run B.goal s B.copy_goal (prepared s) := by
  have saved : (estimate s).mem 5005 = s.mem 5005 := (published_write s).frame _ (.inl (by omega))
  have small : ¬(estimate s).regs R.link > (estimate s).mem 5005 + 262144 := by
    rw [link_eq src,saved]; omega
  have below : ¬(estimate s).regs R.link ≥ 2097152 := by rw [link_eq src]; omega
  refine .store (.store (.assign (.assign (.assign ?_))))
  exact .no (decide_eq_false small) (.no (decide_eq_false below) (.assign (.label .refl)))

/-- Publication precedes both final guards. Only the aggregate check must
leave room for the terminator, so the test on its endpoint is strict. -/
theorem goal_overflow (src : AtGoal p gs s) (node : 3700000 ≤ s.regs R.name)
    (bad : ¬ (s.regs R.out + (body p gs).length ≤ s.mem 5005 + 262144 ∧
      s.regs R.out + (body p gs).length + 1 ≤ 2097152)) :
    ∃ t, Run B.goal s B.bounds t ∧ ∀ k, k < 3700000 → t.mem k = s.mem k := by
  have saved : (estimate s).mem 5005 = s.mem 5005 := (published_write s).frame _ (.inl (by omega))
  have link := link_eq src
  refine ⟨estimate s,.store (.store (.assign (.assign (.assign ?_)))),
    fun k lt => (published_write s).frame _ (.inl (by omega))⟩
  by_cases over : (estimate s).regs R.link > (estimate s).mem 5005 + 262144
  · exact .yes (decide_eq_true over) .refl
  have full : (estimate s).regs R.link ≥ 2097152 := by omega
  exact .no (decide_eq_false over) (.yes (decide_eq_true full) .refl)

private theorem after_stores (src : AtGoal p gs s) (node : s.regs R.name + 6 ≤ 8500000)
    (lo : 1048576 ≤ s.regs R.out) (hi : s.regs R.out + (body p gs).length + 1 ≤ 2097152) :
    ∃ t, Run B.copy_goal (prepared s) B.next t ∧ Emit (published s) t (body p gs ++ [0]) := by
  have disjoint : s.regs R.name + 4 + [s.regs R.target,s.regs R.split].length ≤ 8500000 := node
  have goal := (published_write s).keep src.goal (.inr (Nat.le_trans disjoint src.lo))
  have words : Slice (prepared s) R.proof p.tactics :=
    ⟨(published_write s).keep src.script.data (.inr (Nat.le_trans disjoint src.script.lo)),
      src.script.lo,src.script.stop⟩
  have prep : Emit (published s) (prepared s) [] :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,Wrote.nil rfl,rfl⟩
  obtain ⟨t,path,wr⟩ := emit_body (s := prepared s) (p := p) (gs := gs) src.count goal
    src.nonempty src.lo src.split.symm words src.tactics lo hi
  exact ⟨t,path,prep.append wr⟩

theorem finish (line : Cells) (marked : trie.Marked prior n (s.regs R.name) s)
    (node : 3700000 ≤ s.regs R.name) (endNode : s.regs R.name + 6 ≤ 8500000)
    (src : AtGoal p gs s) (lo : 1048576 ≤ s.regs R.out)
    (cap : s.regs R.out + (body p gs).length ≤ s.mem 5005 + 262144)
    (hi : s.regs R.out + (body p gs).length + 1 ≤ 2097152) :
    ∃ t, Run B.goal s B.next t ∧ trie.Live (⟨n,line,.logic p⟩ :: prior) t ∧
      Emit (published s) t (body p gs ++ [0]) := by
  have live : trie.Live (⟨n,line,.logic p⟩ :: prior) (published s) :=
    trie.publish (p := p) marked src.lo src.split src.bound src.nonempty src.goal
  obtain ⟨t,path,wr⟩ := after_stores src endNode lo hi
  have stop : t.regs R.out ≤ 2097152 := by
    rw [wr.out,List.length_append,List.length_singleton,←Nat.add_assoc]; exact hi
  exact ⟨t,(publish_run src node cap hi).trans path,trie.live_frame live (wr.table lo stop),wr⟩

end FormLang.Stage2.ModuleGuest.Expansion
